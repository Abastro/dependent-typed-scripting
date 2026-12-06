"""Executable model of rerun safety, for docs/rerun-safety.md.

A script is safe to rerun if being killed part-way and started again from the
top, any number of times, ends in the same state as one uninterrupted run.
This module makes that definition executable on a toy world and uses it to
judge two static rules:

- the naive rule, "every step is idempotent on its own", which is unsound;
- the footprint rule of the design, which looks at what each step reads and
  writes.

    steps --naive_rule / footprint_problems--> accepted or not
          --is_rerun_safe-------------------> safe or not, by running it

`is_rerun_safe` knows nothing about either rule.

The world is a mapping from resource names to values. A missing name means
the resource does not exist. Steps stand for kinds of shell command.
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import product

World = dict  # resource name -> value

# Resources that the outside world changes between runs, like a clock.
VOLATILE = frozenset({"clock"})

# What a step that is not atomic leaves in what it writes when killed inside.
TORN = "torn"


class StepFailed(Exception):
    """A step refused to run, as a command exits non-zero."""


class Killed(Exception):
    """The process was killed."""


# --- Steps --------------------------------------------------------------------
#
# Each step declares what it reads and writes, as a command declaration would.
# `ensure` marks a step that reads what it writes and claims that repeating it
# changes nothing. `atomic` says a kill leaves either none or all of its effect.
# `idempotent_alone` is what the naive rule looks at.


@dataclass(frozen=True)
class Put:
    """Overwrite a resource without looking at it, like `cp -T` or `> file`."""

    target: str
    value: int
    ensure = False
    atomic = False
    idempotent_alone = True

    reads = property(lambda self: ())
    writes = property(lambda self: (self.target,))

    def apply(self, world: World) -> None:
        world[self.target] = self.value


@dataclass(frozen=True)
class Remove:
    """Delete a resource whether or not it exists, like `rm -f`."""

    target: str
    ensure = False
    atomic = True
    idempotent_alone = True

    reads = property(lambda self: ())
    writes = property(lambda self: (self.target,))

    def apply(self, world: World) -> None:
        world.pop(self.target, None)


@dataclass(frozen=True)
class Copy:
    """Overwrite `target` with the value of `source`, which must exist."""

    source: str
    target: str
    ensure = False
    atomic = False
    idempotent_alone = True

    reads = property(lambda self: (self.source,))
    writes = property(lambda self: (self.target,))

    def apply(self, world: World) -> None:
        if self.source not in world:
            raise StepFailed(f"{self.source} does not exist")
        world[self.target] = world[self.source]


@dataclass(frozen=True)
class Rename:
    """Move `source`, which must exist, over `target` in one step, like `mv -T`."""

    source: str
    target: str
    ensure = False
    atomic = True
    idempotent_alone = False

    reads = property(lambda self: (self.source,))
    writes = property(lambda self: (self.target, self.source))

    def apply(self, world: World) -> None:
        if self.source not in world:
            raise StepFailed(f"{self.source} does not exist")
        world[self.target] = world.pop(self.source)


@dataclass(frozen=True)
class Create:
    """Create a resource that must not exist, like `mkdir` or `git tag`."""

    target: str
    value: int
    ensure = False
    atomic = True
    idempotent_alone = False

    reads = property(lambda self: (self.target,))
    writes = property(lambda self: (self.target,))

    def apply(self, world: World) -> None:
        if self.target in world:
            raise StepFailed(f"{self.target} already exists")
        world[self.target] = self.value


@dataclass(frozen=True)
class Append:
    """Add to a resource, like `>> file`."""

    target: str
    value: int
    ensure = False
    atomic = False
    idempotent_alone = False

    reads = property(lambda self: (self.target,))
    writes = property(lambda self: (self.target,))

    def apply(self, world: World) -> None:
        current = world.get(self.target, ())
        if not isinstance(current, tuple):
            current = (current,)
        world[self.target] = current + (self.value,)


@dataclass(frozen=True)
class Ensure:
    """Make a resource hold a value: create it, accept it if equal, else fail.

    The three outcomes are those of an idempotency token: created, already
    equal, conflict.
    """

    target: str
    value: int
    atomic: bool = True
    ensure = True
    idempotent_alone = True

    reads = property(lambda self: (self.target,))
    writes = property(lambda self: (self.target,))

    def apply(self, world: World) -> None:
        if self.target not in world:
            world[self.target] = self.value
        elif world[self.target] != self.value:
            raise StepFailed(f"{self.target} exists with a different value")


@dataclass(frozen=True)
class EnsureExists:
    """Create a resource if it is missing and leave it otherwise, like `mkdir -p`."""

    target: str
    atomic: bool = True
    ensure = True
    idempotent_alone = True

    reads = property(lambda self: (self.target,))
    writes = property(lambda self: (self.target,))

    def apply(self, world: World) -> None:
        world.setdefault(self.target, 0)


@dataclass(frozen=True)
class Require:
    """A check that a resource exists (or, with `absent`, that it does not)."""

    target: str
    absent: bool = False
    ensure = False
    atomic = True
    idempotent_alone = True

    reads = property(lambda self: (self.target,))
    writes = property(lambda self: ())

    def apply(self, world: World) -> None:
        if (self.target in world) == self.absent:
            raise StepFailed(f"{self.target} is {'present' if self.absent else 'missing'}")


@dataclass(frozen=True)
class Unless:
    """Run `body` only if `guard` does not exist: the `test -e x || ...` idiom."""

    guard: str
    body: tuple


# --- The definition: run it, kill it, run it again ------------------------------


def execute(steps: tuple, world: World, kill_after: int | None = None, tear: bool = False) -> None:
    """Run `steps` on `world` in place.

    With `kill_after=k`, raise Killed once k steps have completed. With `tear`,
    the kill lands inside the next step, which leaves TORN in what it writes
    unless it is atomic.
    """
    remaining = kill_after

    def run(steps: tuple) -> None:
        nonlocal remaining
        for step in steps:
            if isinstance(step, Unless):
                if step.guard not in world:
                    run(step.body)
                continue
            if remaining == 0:
                if tear and not step.atomic:
                    for name in step.writes:
                        world[name] = TORN
                raise Killed
            if remaining is not None:
                remaining -= 1
            step.apply(world)

    run(steps)


def is_rerun_safe(
    steps: tuple, start: World, max_kills: int = 2, kills_inside_steps: bool = True
) -> bool | None:
    """Whether every interrupted history of `steps` ends as one clean run does.

    Tries every way of killing the script up to `max_kills` times, at each
    step boundary and (unless `kills_inside_steps` is off) inside each step,
    followed by a run to completion. Returns None when the clean run itself
    fails from `start`, since then there is nothing to compare with.
    """
    length = _count(steps)

    def run_once(world: World, run_number: int, kill: tuple | None) -> str:
        for name in VOLATILE:
            world[name] = run_number  # the outside world moved on
        try:
            execute(steps, world, *(kill or (None, False)))
        except Killed:
            return "killed"
        except StepFailed:
            return "failed"
        return "done"

    def visible(world: World) -> World:
        return {name: value for name, value in world.items() if name not in VOLATILE}

    clean = dict(start)
    if run_once(clean, 0, None) != "done":
        return None

    kill_points = list(product(range(length + 1), (False, True) if kills_inside_steps else (False,)))
    for kills in range(1, max_kills + 1):
        for history in product(kill_points, repeat=kills):
            world = dict(start)
            for run_number, kill in enumerate(history):
                if run_once(world, run_number, kill) == "failed":
                    return False
            if run_once(world, len(history), None) != "done":
                return False
            if visible(world) != visible(clean):
                return False
    return True


def _count(steps: tuple) -> int:
    return sum(_count(s.body) if isinstance(s, Unless) else 1 for s in steps)


# --- The naive rule ---------------------------------------------------------------


def naive_rule(steps: tuple) -> bool:
    """Accept when every step is idempotent on its own."""
    return all(
        naive_rule(s.body) if isinstance(s, Unless) else s.idempotent_alone for s in steps
    )


# --- The footprint rule -----------------------------------------------------------


@dataclass(frozen=True)
class FootprintRules:
    """The parts of the footprint rule that can be switched off.

    The defaults are the rule of the design. The tests switch each part off to
    confirm that the model then finds an unsafe script.
    """

    no_write_after_exposed_read: bool = True
    self_reader_must_be_ensure: bool = True
    ensure_must_be_atomic: bool = True
    no_volatile_reads: bool = True
    # The three conditions on a guarded block that publishes its own guard.
    guarded_publish_is_last: bool = True
    guarded_publish_is_atomic: bool = True
    guarded_body_writes_are_fresh: bool = True


def footprint_problems(steps: tuple, rules: FootprintRules = FootprintRules()) -> list[str]:
    """Why `steps` cannot be shown safe to rerun from footprints; empty if it can.

    A read is *exposed* when the script has not itself overwritten the
    resource first, so the value read comes from before the script started
    and a rerun may see something else there.

    The rule: nothing may write a resource after an exposed read of it. A step
    may write what it itself exposed-read only if it is an atomic `ensure`.
    No step may read a resource the outside world changes between runs.

    One exception builds an ensure out of parts. In `Unless(guard, body)` the
    body may write the guard it was tested on, if that write is the body's
    last step, is atomic, and nothing else the body writes was written
    earlier in the script.
    """
    problems: list[str] = []
    overwritten: set[str] = set()  # by a write that always runs and did not read it first
    written: set[str] = set()  # by any write so far
    exposed: set[str] = set()

    def check(step, within: set[str] | None = None, may_publish: str | None = None) -> None:
        """Check one step. `within` is what the enclosing guarded body has
        overwritten so far, or None for a step that always runs."""
        determined = overwritten | (within or set())
        newly_exposed = {r for r in step.reads if r not in determined and r not in exposed}
        for name in step.reads:
            if name in VOLATILE and rules.no_volatile_reads:
                problems.append(f"{step} reads {name}, which changes between runs")

        for name in step.writes:
            if name in newly_exposed:
                if rules.self_reader_must_be_ensure and not step.ensure:
                    problems.append(f"{step} changes {name} depending on what it found there")
                elif rules.ensure_must_be_atomic and not step.atomic:
                    problems.append(f"{step} is not atomic, so a kill can leave {name} half-made")
            elif name in exposed and name != may_publish and rules.no_write_after_exposed_read:
                problems.append(f"{step} writes {name} after the script read it")

        exposed.update(newly_exposed)
        written.update(step.writes)
        (overwritten if within is None else within).update(set(step.writes) - set(step.reads))

    def publishes_its_guard(block: Unless) -> bool:
        """Whether `block` is a guarded publish: stage, then make the guard exist."""
        if block.guard in written:
            return False
        writers = [i for i, step in enumerate(block.body) if block.guard in step.writes]
        if not writers:
            return False
        if rules.guarded_publish_is_last and writers != [len(block.body) - 1]:
            return False
        if rules.guarded_publish_is_atomic and not all(block.body[i].atomic for i in writers):
            return False
        staged = {name for step in block.body for name in step.writes} - {block.guard}
        if rules.guarded_body_writes_are_fresh and staged & written:
            return False
        return True

    for step in steps:
        if not isinstance(step, Unless):
            check(step)
            continue
        may_publish = step.guard if publishes_its_guard(step) else None
        if step.guard not in overwritten:
            exposed.add(step.guard)
        within: set[str] = set()
        for inner in step.body:
            check(inner, within, may_publish)

    return problems


# --- Reconciling scripts: a plan computed from what was observed -------------------
#
# A reconciling script observes some state, plans actions from it, and applies
# them. The footprint rule rejects every such script, because it writes what
# it read. Whether one is safe to rerun is instead a property of two pure
# functions, `plan` and `apply`, which can be tested or proved without running
# anything on the world.


def is_restartable(plan, apply, state) -> bool | None:
    """Whether stopping after any prefix of the plan and replanning ends the same.

    `plan(state)` returns a list of actions, or None to refuse. `apply(action,
    state)` returns the next state. This is the proposition a script author
    would have to discharge. Returns None when the plan refuses the starting
    state, since then there is no clean run to compare with.
    """

    def finish(state):
        actions = plan(state)
        if actions is None:
            return None
        for action in actions:
            state = apply(action, state)
        return state

    expected = finish(state)
    if expected is None:
        return None
    for action in plan(state):
        state = apply(action, state)
        if finish(state) != expected:
            return False
    return True


# The backup rotation of sketch 1. The state is the set of backup dates in
# the directory.


def apply_backup(action: tuple, directory: frozenset) -> frozenset:
    kind, date = action
    return directory | {date} if kind == "publish" else directory - {date}


def naive_backup_plan(today: int, keep: int):
    """Sketch 1's plan with publishing made repeatable, and nothing else changed."""

    def plan(directory: frozenset) -> list[tuple]:
        newest_first = sorted(directory, reverse=True)
        return [("publish", today)] + [("remove", d) for d in newest_first[keep - 1 :]]

    return plan


def careful_backup_plan(today: int, keep: int):
    """The same, but today's backup is not counted among the existing ones."""
    naive = naive_backup_plan(today, keep)
    return lambda directory: naive(directory - {today})


# The release of sketch 2. The state is two sets of (version, commit) pairs:
# the local tags and the tags on the remote.


def apply_release(action: tuple, state: tuple) -> tuple:
    kind, tag = action
    local, remote = state
    return (local | {tag}, remote) if kind == "tag" else (local, remote | {tag})


def naive_release_plan(version: int, commit: int):
    """Sketch 2's check, that every existing release is older, then tag and push."""

    def plan(state: tuple) -> list[tuple] | None:
        local, remote = state
        if any(v >= version for v, _ in local):
            return None
        return [("tag", (version, commit)), ("push", (version, commit))]

    return plan


def careful_release_plan(version: int, commit: int):
    """Admit this release at this commit as already done, and skip what exists."""

    def plan(state: tuple) -> list[tuple] | None:
        local, remote = state
        this = (version, commit)
        if any(v >= version and (v, c) != this for v, c in local | remote):
            return None
        return [(kind, this) for kind, tags in (("tag", local), ("push", remote)) if this not in tags]

    return plan
