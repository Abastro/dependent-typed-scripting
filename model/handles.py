"""Executable model of the handle form from docs/design-notes.md.

The design claims that a block with the two exits `out` and `fail` is surface
syntax: it expands into a core program that has only sequencing, case
analysis and linear handles, with each `fail` turned into explicit abandon
calls. This module states that claim in a form that can be tested.

    surface block --expand--> core program --check_linear--> accepted or not
                                           --run---------> trace violations

`expand` applies the surface rules and rejects blocks that break them.
`check_linear` and `run` know nothing about the surface rules. They are the
independent judges: one static, one by execution with random failures.

Only handles are modelled. Values, types, evidence and the parse phase are
left out, because the sketches showed that they do not take part in how
handles are released.
"""

from __future__ import annotations

import random
from dataclasses import dataclass
from itertools import count
from typing import Callable


# --- Surface language -------------------------------------------------------
#
# A block is a tuple of statements. Every operation on the world can fail, and
# carries the statements to run when it does (`on_failure`), which must leave
# the block. This is the `pattern := op else handler` form of the syntax
# sketch.


@dataclass(frozen=True)
class Out:
    """Leave the block normally, moving `gives` to the caller.

    No other handle of the block may still be held.
    """

    gives: tuple = ()


@dataclass(frozen=True)
class Fail:
    """Leave the block with a failure, moving `gives` to the caller.

    Every other handle the block holds is abandoned.
    """

    gives: tuple = ()


Body = tuple  # of statements
ABANDON_ALL: Body = (Fail(),)


@dataclass(frozen=True)
class Acquire:
    """Obtain a new handle. On failure nothing was acquired."""

    handle: str
    on_failure: Body = ABANDON_ALL


@dataclass(frozen=True)
class Use:
    """Borrow a handle. It stays held whether or not the operation fails."""

    handle: str
    on_failure: Body = ABANDON_ALL


@dataclass(frozen=True)
class Close:
    """Consume a handle. It is gone even when closing fails."""

    handle: str
    on_failure: Body = ABANDON_ALL


@dataclass(frozen=True)
class Publish:
    """Consume a handle. On failure the handle comes back and is still held."""

    handle: str
    on_failure: Body = ABANDON_ALL


@dataclass(frozen=True)
class If:
    then: Body
    orelse: Body


@dataclass(frozen=True)
class Loop:
    """Run the body zero or more times."""

    body: Body


@dataclass(frozen=True)
class Block:
    """A nested block whose outcome the enclosing block does not inspect.

    Both exits resume the enclosing block, so neither may move a handle.
    """

    body: Body


@dataclass(frozen=True)
class Call:
    """A block used as a function that takes and returns handles.

    `takes` are handles of the caller that the callee now owns. `out` resumes
    the caller; `fail` runs `on_failure`. Either may give handles back or hand
    over new ones.
    """

    body: Body
    takes: tuple = ()
    on_failure: Body = ABANDON_ALL


# --- Core language ----------------------------------------------------------
#
# A core program is a tree. Each operation names what follows on success and
# on failure, so there is no implicit control flow and no notion of a block.


@dataclass(frozen=True)
class CReturn:
    pass


@dataclass(frozen=True)
class CAcquire:
    handle: str
    ok: object
    err: object


@dataclass(frozen=True)
class CUse:
    handle: str
    ok: object
    err: object


@dataclass(frozen=True)
class CClose:
    handle: str
    ok: object
    err: object


@dataclass(frozen=True)
class CPublish:
    handle: str
    ok: object
    err: object


@dataclass(frozen=True)
class CAbandon:
    """Release a handle. Abandoning may report a failure but always releases."""

    handle: str
    next: object


@dataclass(frozen=True)
class CIf:
    then: object
    orelse: object


@dataclass(frozen=True)
class CLoop:
    """Run `body` some number of times, then `after`.

    The body ends each iteration with `CContinue(loop)`. It may also run on to
    a `CReturn`, or to the `CContinue` of an enclosing loop, which leaves this
    loop for good.
    """

    loop: int
    body: object
    after: object


@dataclass(frozen=True)
class CContinue:
    loop: int


# --- Expansion --------------------------------------------------------------


class Rejected(Exception):
    """The block breaks a surface rule."""


@dataclass(frozen=True)
class Rules:
    """The surface rules that can be switched off.

    The defaults are the rules of the design. The tests switch each one off to
    confirm that the model notices: a model that accepts a broken rule would
    prove nothing by accepting the real ones.
    """

    out_requires_nothing_held: bool = True
    failed_publish_returns_handle: bool = True
    loop_body_keeps_handles: bool = True
    # Without this, a callee can abandon a handle older than ones its caller
    # still holds, which breaks newest-first order across the two blocks.
    call_takes_newest_only: bool = True
    # Without this, a callee can abandon a handle and hand a newer one to its
    # caller, which may then abandon the newer one second.
    fail_gives_oldest_only: bool = True


# Handles held at a point in a block, oldest first, each with the nesting
# depth of the block that acquired it. The order is the acquisition order that
# `fail` reverses.
Held = tuple  # of (handle name, depth)


@dataclass(frozen=True)
class Exits:
    """What follows each way of leaving a block, given the handles moved out."""

    out: Callable[[tuple], object]
    fail: Callable[[tuple], object]


def expand(block: Body, rules: Rules = Rules()) -> object:
    """Expand a surface block into a core program.

    Raises Rejected if the block breaks a surface rule.
    """
    loop_ids = count()

    def expand_from(
        stmts: Body,
        held: Held,
        depth: int,
        exits: Exits,
        fall_through: Callable[[Held], object],
    ) -> object:
        """Expand `stmts` when `held` is held on entry.

        `exits` gives what runs after the enclosing block leaves by `out` or
        by `fail`, given the handles it moves to its caller.
        `fall_through` gives what runs if the statements end without exiting,
        given what is held at that point.
        """
        if not stmts:
            return fall_through(held)
        stmt, rest = stmts[0], stmts[1:]

        # The statements after this one are reached from several places (the
        # two arms of an `if`, every exit of a nested block). Expanding them
        # once per set of held handles and sharing the result keeps the core
        # program a graph of modest size instead of an exponential tree.
        continuations: dict[Held, object] = {}

        def then(held_after: Held) -> object:
            if held_after not in continuations:
                continuations[held_after] = expand_from(rest, held_after, depth, exits, fall_through)
            return continuations[held_after]

        def on_failure(handler: Body, held_then: Held) -> object:
            return expand_from(handler, held_then, depth, exits, _must_exit)

        own = [name for name, d in held if d == depth]

        def split_own(gives: tuple) -> tuple[tuple, list]:
            """The block's handles that move to the caller, and those that stay."""
            if not set(gives) <= set(own):
                raise Rejected(f"cannot move {gives}: not handles of this block")
            moved = tuple(name for name in own if name in gives)  # oldest first
            return moved, [name for name in own if name not in gives]

        match stmt:
            case Out(gives):
                moved, kept = split_own(gives)
                if rules.out_requires_nothing_held and kept:
                    raise Rejected(f"out while still holding {kept}")
                return exits.out(moved)

            case Fail(gives):
                moved, kept = split_own(gives)
                if rules.fail_gives_oldest_only and own[: len(moved)] != list(moved):
                    raise Rejected(f"fail would abandon {kept} but keep the newer {moved}")
                core = exits.fail(moved)
                for name in kept:  # wrapping oldest first puts the newest outermost
                    core = CAbandon(name, core)
                return core

            case Acquire(name, handler):
                if name in _names(held):
                    raise Rejected(f"{name} is already held")
                return CAcquire(
                    name,
                    ok=then(held + ((name, depth),)),
                    err=on_failure(handler, held),
                )

            case Use(name, handler):
                if name not in _names(held):
                    raise Rejected(f"{name} is not held")
                return CUse(name, ok=then(held), err=on_failure(handler, held))

            case Close(name, handler):
                without = _release_own(name, held, depth)
                return CClose(name, ok=then(without), err=on_failure(handler, without))

            case Publish(name, handler):
                without = _release_own(name, held, depth)
                # The returned handle keeps its place in the order: it is the
                # same resource, not a new acquisition.
                held_on_failure = held if rules.failed_publish_returns_handle else without
                return CPublish(
                    name, ok=then(without), err=on_failure(handler, held_on_failure)
                )

            case If(then_body, else_body):
                joins: set[Held] = set()

                def join(held_after: Held) -> object:
                    joins.add(held_after)
                    return then(held_after)

                core = CIf(
                    expand_from(then_body, held, depth, exits, join),
                    expand_from(else_body, held, depth, exits, join),
                )
                if len(joins) > 1:
                    raise Rejected("branches end holding different handles")
                return core

            case Loop(body):
                loop = next(loop_ids)

                def back(held_after: Held) -> object:
                    if rules.loop_body_keeps_handles and held_after != held:
                        raise Rejected("loop body changes what is held")
                    return CContinue(loop)

                return CLoop(
                    loop,
                    body=expand_from(body, held, depth, exits, back),
                    after=then(held),
                )

            case Block(body):
                # A nested block cannot consume the outer block's handles, so
                # the outer block resumes with exactly what it held.
                def resume(moved: tuple) -> object:
                    if moved:
                        raise Rejected("a plain nested block cannot move handles out")
                    return then(held)

                return expand_from(
                    body, held, depth + 1, Exits(out=resume, fail=resume), _must_exit
                )

            case Call(body, takes, handler):
                if not set(takes) <= set(own):
                    raise Rejected(f"cannot pass {takes}: not handles of this block")
                newest = _names(held)[len(held) - len(takes) :]
                if rules.call_takes_newest_only and set(takes) != set(newest):
                    raise Rejected(f"can only pass the newest handles, not {takes}")
                in_callee = tuple(
                    (name, depth + 1 if name in takes else d) for name, d in held
                )

                def held_on_return(moved: tuple) -> Held:
                    # A handle given back keeps its place; a new one is newest.
                    back = [e for e in held if e[0] not in takes or e[0] in moved]
                    for name in moved:
                        if name not in takes:
                            if name in _names(tuple(back)):
                                raise Rejected(f"{name} is already held")
                            back.append((name, depth))
                    return tuple(back)

                # A function has one result type, so all its `out`s must move
                # the same handles, and likewise all its `fail`s.
                moved_by: dict[str, set] = {"out": set(), "fail": set()}
                handlers: dict[Held, object] = {}

                def after_out(moved: tuple) -> object:
                    moved_by["out"].add(moved)
                    return then(held_on_return(moved))

                def after_fail(moved: tuple) -> object:
                    moved_by["fail"].add(moved)
                    held_then = held_on_return(moved)
                    if held_then not in handlers:
                        handlers[held_then] = on_failure(handler, held_then)
                    return handlers[held_then]

                core = expand_from(
                    body, in_callee, depth + 1, Exits(after_out, after_fail), _must_exit
                )
                if any(len(moves) > 1 for moves in moved_by.values()):
                    raise Rejected("exits of one call move different handles")
                return core

        raise TypeError(f"not a statement: {stmt!r}")

    def finish(moved: tuple) -> object:
        if moved:
            raise Rejected("the outermost block has no caller to move handles to")
        return CReturn()

    return expand_from(block, (), 0, Exits(out=finish, fail=finish), _must_exit)


def _must_exit(_held: Held) -> object:
    raise Rejected("a block or failure handler must end with out or fail")


def _names(held: Held) -> list[str]:
    return [name for name, _ in held]


def _release_own(name: str, held: Held, depth: int) -> Held:
    if (name, depth) not in held:
        raise Rejected(f"{name} is not a handle of this block")
    return tuple(entry for entry in held if entry[0] != name)


# --- Static judge: is the core program linear? -------------------------------


class NotLinear(Exception):
    """Some path uses a handle it does not hold, or ends still holding one."""


def check_linear(core: object) -> None:
    """Check that every path consumes each acquired handle exactly once."""
    _linear(core, frozenset(), {}, set())


def _linear(node: object, live: frozenset, loop_entry: dict, seen: set) -> None:
    # Core nodes are shared, so the same node is reached along many paths.
    # A node already checked with the same handles live need not be rechecked:
    # shared nodes sit at one place in the block, hence inside the same loops.
    if (id(node), live) in seen:
        return
    seen.add((id(node), live))

    def need(name: str) -> None:
        if name not in live:
            raise NotLinear(f"{name} used but not held")

    match node:
        case CReturn():
            if live:
                raise NotLinear(f"returns still holding {sorted(live)}")
        case CContinue(loop):
            if live != loop_entry[loop]:
                raise NotLinear("iteration ends holding different handles")
        case CAcquire(name, ok, err):
            if name in live:
                raise NotLinear(f"{name} acquired while held")
            _linear(ok, live | {name}, loop_entry, seen)
            _linear(err, live, loop_entry, seen)
        case CUse(name, ok, err):
            need(name)
            _linear(ok, live, loop_entry, seen)
            _linear(err, live, loop_entry, seen)
        case CClose(name, ok, err):
            need(name)
            _linear(ok, live - {name}, loop_entry, seen)
            _linear(err, live - {name}, loop_entry, seen)
        case CPublish(name, ok, err):
            need(name)
            _linear(ok, live - {name}, loop_entry, seen)
            _linear(err, live, loop_entry, seen)
        case CAbandon(name, rest):
            need(name)
            _linear(rest, live - {name}, loop_entry, seen)
        case CIf(then, orelse):
            _linear(then, live, loop_entry, seen)
            _linear(orelse, live, loop_entry, seen)
        case CLoop(loop, body, after):
            _linear(body, live, loop_entry | {loop: live}, seen)
            _linear(after, live, loop_entry, seen)
        case _:
            raise TypeError(f"not a core node: {node!r}")


# --- Dynamic judge: run the core program against a world ---------------------


class Violation(Exception):
    """A run misused a handle."""


MAX_ITERATIONS = 3
_RETURNED = object()


def run(core: object, rng: random.Random) -> None:
    """Run a core program once, with `rng` deciding failures and branches.

    Raises Violation if the run touches a handle that is not open, opens one
    that is already open, ends with a handle still open, or abandons a handle
    while one acquired after it is still open.
    """
    opened_at: dict[str, int] = {}  # open handles and when each was acquired
    clock = count()

    def release(name: str) -> int:
        if name not in opened_at:
            raise Violation(f"{name} released or used while not open")
        return opened_at.pop(name)

    def step(node: object) -> object:
        """Run to a return or to a continue; say which."""
        while True:
            failed = rng.random() < 0.3
            match node:
                case CReturn():
                    if opened_at:
                        raise Violation(f"ended with {sorted(opened_at)} still open")
                    return _RETURNED
                case CContinue(loop):
                    return loop
                case CAcquire(name, ok, err):
                    if failed:
                        node = err
                    else:
                        if name in opened_at:
                            raise Violation(f"{name} opened twice")
                        opened_at[name] = next(clock)
                        node = ok
                case CUse(name, ok, err):
                    if name not in opened_at:
                        raise Violation(f"{name} used while not open")
                    node = err if failed else ok
                case CClose(name, ok, err):
                    release(name)
                    node = err if failed else ok
                case CPublish(name, ok, err):
                    if failed:
                        if name not in opened_at:
                            raise Violation(f"{name} used while not open")
                        node = err
                    else:
                        release(name)
                        node = ok
                case CAbandon(name, rest):
                    acquired = release(name)
                    if any(other > acquired for other in opened_at.values()):
                        raise Violation("abandoned an older handle before a newer one")
                    node = rest
                case CIf(then, orelse):
                    node = then if rng.random() < 0.5 else orelse
                case CLoop(loop, body, after):
                    for _ in range(rng.randint(0, MAX_ITERATIONS)):
                        ended = step(body)
                        if ended != loop:
                            return ended  # returned, or continued an outer loop
                    node = after
                case _:
                    raise TypeError(f"not a core node: {node!r}")

    step(core)
