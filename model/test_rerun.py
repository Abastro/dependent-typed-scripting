"""Tests for the rerun-safety model.

They establish, on a toy world: that "every step is idempotent" does not make
a script safe to rerun; that the footprint rule does, as far as random search
can tell; that the footprint rule turns away some safe scripts; and that for
scripts which read state and then change it, safety can be stated as a
property of a plan.
"""

import pytest
from hypothesis import event, find, given, settings
from hypothesis import strategies as st

from rerun import (
    Append,
    Copy,
    Create,
    Ensure,
    EnsureExists,
    FootprintRules,
    Put,
    Remove,
    Rename,
    Require,
    Unless,
    apply_backup,
    apply_release,
    careful_backup_plan,
    careful_release_plan,
    footprint_problems,
    is_rerun_safe,
    is_restartable,
    naive_backup_plan,
    naive_release_plan,
    naive_rule,
)

values = st.integers(0, 2)


def scripts_over(resources):
    names = st.sampled_from(resources)
    pairs = st.lists(names, min_size=2, max_size=2, unique=True)
    simple_steps = st.one_of(
        st.builds(Put, names, values),
        st.builds(Remove, names),
        pairs.map(lambda p: Copy(*p)),
        pairs.map(lambda p: Rename(*p)),
        st.builds(Create, names, values),
        st.builds(Append, names, values),
        st.builds(Ensure, names, values, st.booleans()),
        st.builds(EnsureExists, names, st.booleans()),
        st.builds(Require, names, st.booleans()),
    )
    steps = st.one_of(
        simple_steps,
        st.builds(Unless, names, st.lists(simple_steps, max_size=3).map(tuple)),
    )
    return st.lists(steps, min_size=1, max_size=5).map(tuple)


scripts = scripts_over(["a", "b", "c", "clock"])
scripts_without_clock = scripts_over(["a", "b", "c"])
worlds = st.dictionaries(st.sampled_from(["a", "b", "c"]), values)


# --- The naive rule is unsound ------------------------------------------------------


def test_a_script_of_idempotent_steps_can_be_unsafe_to_rerun():
    # Kills land only between steps and nothing reads the clock, so the fault
    # found is neither a half-written file nor a changing input. It is in how
    # the steps combine.
    def naive_accepts_but_unsafe(case):
        script, start = case
        return naive_rule(script) and is_rerun_safe(script, start, kills_inside_steps=False) is False

    script, start = find(
        st.tuples(scripts_without_clock, worlds),
        naive_accepts_but_unsafe,
        settings=settings(max_examples=20000, deadline=None),
    )
    assert footprint_problems(script), "the footprint rule should reject it"
    print(f"\nsmallest counterexample found: {script} from {start}")


def test_check_then_write_is_the_shortest_counterexample():
    script = (Require("a", absent=True), Put("a", 1))
    assert naive_rule(script)
    assert is_rerun_safe(script, {}, kills_inside_steps=False) is False
    assert footprint_problems(script)


def test_copy_then_delete_is_the_published_counterexample():
    script = (Copy("a", "b"), Remove("a"))
    assert naive_rule(script)
    assert is_rerun_safe(script, {"a": 1}) is False
    assert footprint_problems(script)


# --- The footprint rule is sound ----------------------------------------------------


@settings(max_examples=5000, deadline=None)
@given(scripts, worlds)
def test_scripts_the_footprint_rule_accepts_are_safe_to_rerun(script, start):
    if footprint_problems(script):
        event("rejected")
        return
    verdict = is_rerun_safe(script, start)
    event(f"accepted, clean run {'fails' if verdict is None else 'succeeds'}")
    assert verdict is not False


@pytest.mark.parametrize(
    "weakened, script",
    [
        (
            FootprintRules(no_write_after_exposed_read=False),
            (Require("a", absent=True), Put("a", 1)),
        ),
        (FootprintRules(self_reader_must_be_ensure=False), (Create("a", 1),)),
        (FootprintRules(ensure_must_be_atomic=False), (Ensure("a", 1, atomic=False),)),
        (FootprintRules(no_volatile_reads=False), (Copy("clock", "a"),)),
        (
            FootprintRules(guarded_publish_is_last=False),
            (Unless("a", (Create("a", 1), Put("b", 1))),),
        ),
        (FootprintRules(guarded_publish_is_atomic=False), (Unless("a", (Put("a", 1),)),)),
        (
            FootprintRules(guarded_body_writes_are_fresh=False),
            (Remove("b"), Unless("a", (Put("b", 1), Create("a", 1)))),
        ),
    ],
)
def test_each_part_of_the_footprint_rule_is_needed(weakened, script):
    # Without the part, the rule accepts a script that is unsafe from the
    # empty world.
    assert not footprint_problems(script, weakened)
    assert footprint_problems(script)
    assert is_rerun_safe(script, {}) is False


# --- What the footprint rule accepts and what it turns away -------------------------


@pytest.mark.parametrize(
    "script",
    [
        pytest.param((Put("a", 1), Put("b", 2)), id="plain overwrites"),
        pytest.param((Put("a", 0), Append("a", 1), Append("a", 2)), id="truncate then append"),
        pytest.param((Remove("a"), Create("a", 1)), id="clear then create"),
        pytest.param((Ensure("a", 1), Copy("a", "b")), id="ensure then use"),
        pytest.param((Put("tmp", 1), Rename("tmp", "a")), id="stage then rename"),
        pytest.param((Unless("a", (Create("a", 1),)),), id="guarded create"),
        pytest.param(
            (Unless("a", (Copy("b", "tmp"), Rename("tmp", "a"))),), id="guarded stage then rename"
        ),
    ],
)
def test_accepted_and_safe(script):
    assert not footprint_problems(script)
    assert is_rerun_safe(script, {"b": 2}) is True


@pytest.mark.parametrize(
    "script, start",
    [
        pytest.param((Append("a", 1),), {}, id="bare append"),
        pytest.param((Create("a", 1),), {}, id="bare create"),
        pytest.param((Ensure("a", 1), Put("a", 2)), {}, id="overwrite after ensure"),
        pytest.param((Copy("clock", "a"),), {}, id="stamping with the clock"),
        pytest.param((EnsureExists("a", atomic=False), Require("a")), {}, id="ensure that can be half-made"),
        # The stamp-file fault: a kill inside the write leaves a half-made
        # file that the guard then takes for a finished one.
        pytest.param((Unless("a", (Put("a", 1),)),), {}, id="guarded write in place"),
        pytest.param((Rename("a", "b"),), {"a": 1}, id="bare rename"),
        pytest.param(
            (Remove("b"), Unless("a", (Put("b", 1), Create("a", 1)))),
            {},
            id="guarded block whose work an earlier step undoes",
        ),
    ],
)
def test_rejected_and_unsafe(script, start):
    assert footprint_problems(script)
    assert is_rerun_safe(script, start) is False


def test_the_footprint_rule_turns_away_some_safe_scripts():
    # Read a value, then replace it with one computed from it that the next
    # run computes the same way. Safe, and beyond what footprints can show.
    script = (Require("a"), Put("a", 1))
    assert is_rerun_safe(script, {"a": 1}) is True
    assert footprint_problems(script)


# --- The release script of sketch 2 --------------------------------------------------

COMMIT = 1


def test_the_release_sketch_as_written_gets_stuck_after_a_kill():
    # Check no such release exists, create the tag, push it.
    script = (Require("tag", absent=True), Create("tag", COMMIT), Ensure("remote", COMMIT))
    assert footprint_problems(script)
    assert is_rerun_safe(script, {}) is False


def test_an_ensure_does_not_rescue_the_release_sketch_while_the_check_stays():
    script = (Require("tag", absent=True), Ensure("tag", COMMIT), Ensure("remote", COMMIT))
    assert footprint_problems(script)
    assert is_rerun_safe(script, {}) is False


def test_the_release_sketch_with_ensure_and_no_check_is_safe():
    script = (Ensure("tag", COMMIT), Ensure("remote", COMMIT))
    assert not footprint_problems(script)
    assert is_rerun_safe(script, {}) is True


# --- Reconciling scripts ---------------------------------------------------------------

directories = st.frozensets(st.integers(1, 9), max_size=6)
todays = st.integers(1, 10)
keeps = st.integers(1, 4)


@given(directories, todays, keeps)
def test_the_careful_backup_plan_is_restartable(directory, today, keep):
    assert is_restartable(careful_backup_plan(today, keep), apply_backup, directory)


def test_the_naive_backup_plan_deletes_the_backup_it_just_made():
    assert is_restartable(naive_backup_plan(today=1, keep=1), apply_backup, frozenset()) is False


tag_sets = st.frozensets(st.tuples(st.integers(1, 4), st.integers(0, 1)), max_size=4)
versions = st.integers(1, 4)
commits = st.integers(0, 1)


@settings(max_examples=1000)
@given(tag_sets, tag_sets, versions, commits)
def test_the_careful_release_plan_is_restartable(local, remote, version, commit):
    verdict = is_restartable(careful_release_plan(version, commit), apply_release, (local, remote))
    event("refused" if verdict is None else "planned")
    assert verdict is not False


def test_the_naive_release_plan_refuses_its_own_tag():
    start = (frozenset(), frozenset())
    assert is_restartable(naive_release_plan(version=1, commit=0), apply_release, start) is False
