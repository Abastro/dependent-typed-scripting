"""Tests for the handle-form model.

The central property is the design's claim: every block the surface rules
accept expands to a linear core program, and running that program never
misuses or leaks a handle whatever fails.
"""

import random

import pytest
from hypothesis import HealthCheck, event, find, given, settings
from hypothesis import strategies as st
from hypothesis.errors import NoSuchExample

from handles import (
    ABANDON_ALL,
    Acquire,
    Block,
    CAbandon,
    CPublish,
    Call,
    Close,
    Fail,
    If,
    Loop,
    NotLinear,
    Out,
    Publish,
    Rejected,
    Rules,
    Use,
    Violation,
    check_linear,
    expand,
    run,
)

HANDLES = "abc"
RUNS_PER_BLOCK = 25


# --- Generators -------------------------------------------------------------

names = st.sampled_from(HANDLES)
handlers = st.sampled_from([ABANDON_ALL, (Out(),)])
moves = st.one_of(st.just(()), st.lists(names, max_size=2, unique=True).map(tuple))


def bodies(statements):
    return st.lists(statements, max_size=5).map(tuple)


operations = st.one_of(
    st.builds(Out, moves),
    st.builds(Fail, moves),
    st.builds(Acquire, names, handlers),
    st.builds(Use, names, handlers),
    st.builds(Close, names, handlers),
    st.builds(Publish, names, handlers),
)

statements = st.recursive(
    operations,
    lambda inner: st.one_of(
        st.builds(If, bodies(inner), bodies(inner)),
        st.builds(Loop, bodies(inner)),
        st.builds(Block, bodies(inner).map(lambda body: body + (Fail(),))),
        st.builds(Call, bodies(inner).map(lambda body: body + (Fail(),)), moves, handlers),
    ),
    max_leaves=12,
)

# Any block at all, most of which break a rule. A trailing `fail` keeps the
# share of accepted blocks useful, since `fail` is valid wherever it appears.
arbitrary_blocks = bodies(statements).map(lambda body: body + (Fail(),))


@st.composite
def rule_following_blocks(draw):
    """Blocks built by only ever taking a step the rules allow.

    This restates the rules a second time, as a generator. The test that these
    blocks are accepted checks the two statements against each other.
    """
    return _block(draw, outer=(), depth=0, budget=3)


def _block(draw, outer, depth, budget):
    """A complete block: it ends with out or fail."""
    body, own = _steps(draw, outer, own=(), depth=depth, budget=budget)
    if draw(st.booleans()):
        return body + (Fail(),)
    return body + _release_all(draw, own) + (Out(),)


def _steps(draw, outer, own, depth, budget, may_release=True):
    """Statements that do not exit, and the block's own handles afterwards.

    `outer` are handles of enclosing blocks, which may only be borrowed.
    With `may_release` off, handles held on entry are still held at the end.
    """
    body = ()
    for _ in range(draw(st.integers(0, 4))):
        free = [h for h in HANDLES if h not in outer + own]
        choices = ["if", "loop", "block", "call"] if budget else []
        if free:
            choices.append("acquire")
        if outer + own:
            choices.append("use")
        if own and may_release:
            choices.append("release")
        if not choices:
            break
        match draw(st.sampled_from(choices)):
            case "acquire":
                name = draw(st.sampled_from(free))
                body += (Acquire(name),)
                own += (name,)
            case "use":
                body += (Use(draw(st.sampled_from(outer + own))),)
            case "release":
                name = draw(st.sampled_from(own))
                body += (draw(st.sampled_from([Close, Publish]))(name),)
                own = tuple(h for h in own if h != name)
            case "if":
                body += (
                    If(
                        _neutral(draw, outer, own, depth, budget - 1),
                        _neutral(draw, outer, own, depth, budget - 1),
                    ),
                )
            case "loop":
                body += (Loop(_neutral(draw, outer, own, depth, budget - 1)),)
            case "block":
                body += (Block(_block(draw, outer + own, depth + 1, budget - 1)),)
            case "call":
                # Pass some of the newest handles; keep them if they may not go.
                passed = own[len(own) - draw(st.integers(0, len(own))) :] if may_release else ()
                kept = own[: len(own) - len(passed)]
                callee, theirs = _steps(draw, outer + kept, passed, depth + 1, budget - 1)
                returned = tuple(h for h in theirs if draw(st.booleans()))
                rest = tuple(h for h in theirs if h not in returned)
                body += (Call(callee + _release_all(draw, rest) + (Out(returned),), passed),)
                own = kept + tuple(h for h in passed if h in returned) + tuple(
                    h for h in returned if h not in passed
                )
    return body, own


def _neutral(draw, outer, own, depth, budget):
    """Statements that end holding what they started with, or that exit."""
    body, after = _steps(draw, outer, own, depth, budget, may_release=False)
    if draw(st.integers(0, 3)) == 0:
        return body + (Fail(),)
    extra = tuple(h for h in after if h not in own)
    return body + _release_all(draw, extra)


def _release_all(draw, handles):
    order = draw(st.permutations(handles))
    return tuple(draw(st.sampled_from([Close, Publish]))(h) for h in order)


# --- The claim ---------------------------------------------------------------


def assert_safe(core):
    check_linear(core)
    for seed in range(RUNS_PER_BLOCK):
        run(core, random.Random(seed))


@settings(max_examples=3000, deadline=None, suppress_health_check=[HealthCheck.too_slow])
@given(st.one_of(arbitrary_blocks, rule_following_blocks()))
def test_accepted_blocks_expand_to_safe_linear_programs(block):
    try:
        core = expand(block)
    except Rejected:
        event("rejected")
        return
    event("accepted")
    assert_safe(core)


@settings(max_examples=1000, deadline=None)
@given(rule_following_blocks())
def test_blocks_built_by_following_the_rules_are_accepted(block):
    assert_safe(expand(block))


# --- The model can tell a broken rule from a sound one ------------------------


@pytest.mark.parametrize(
    "broken",
    [
        Rules(out_requires_nothing_held=False),
        Rules(failed_publish_returns_handle=False),
        Rules(loop_body_keeps_handles=False),
    ],
)
def test_switching_off_a_rule_lets_an_unsafe_block_through(broken):
    def unsafe_under_broken_rules(block):
        try:
            core = expand(block, broken)
        except Rejected:
            return False
        try:
            assert_safe(core)
        except (NotLinear, Violation):
            return True
        return False

    try:
        find(
            arbitrary_blocks,
            unsafe_under_broken_rules,
            settings=settings(max_examples=20000, deadline=None),
        )
    except NoSuchExample:
        pytest.fail(f"no unsafe block found with {broken}")


def test_passing_an_older_handle_breaks_abandon_order_unless_the_rule_forbids_it():
    # Random search did not find this one within its budget, so it is given.
    # The callee abandons `a` while the caller still holds the newer `b`.
    block = (Acquire("a"), Acquire("b"), Call((Fail(),), takes=("a",)), Out())
    with pytest.raises(Rejected):
        expand(block)
    core = expand(block, Rules(call_takes_newest_only=False))
    check_linear(core)  # linear all the same: the fault is only in the order
    with pytest.raises(Violation, match="older handle before a newer"):
        for seed in range(RUNS_PER_BLOCK):
            run(core, random.Random(seed))


def test_failing_with_the_newest_handle_breaks_abandon_order_unless_the_rule_forbids_it():
    # Random search did not find this one either. It was found while writing
    # the rules for calls in Lean. The callee abandons `a` and hands the newer
    # `b` to its caller, whose handler then abandons `b`. The detour through
    # `out` in the handlers is what lets every `fail` of the call move `b`.
    callee = (
        Acquire("a", on_failure=(Out(),)),
        Acquire("b", on_failure=(Close("a", on_failure=(Out(),)), Out())),
        Fail(gives=("b",)),
    )
    block = (Call(callee), Out())
    with pytest.raises(Rejected):
        expand(block)
    core = expand(block, Rules(fail_gives_oldest_only=False))
    check_linear(core)  # linear all the same: the fault is only in the order
    with pytest.raises(Violation, match="older handle before a newer"):
        for seed in range(RUNS_PER_BLOCK):
            run(core, random.Random(seed))


# --- Examples ------------------------------------------------------------------

BACKUP = (
    Acquire("dir"),
    Use("dir"),  # list
    Acquire("staged"),
    Use("staged"),  # fill from tar
    Publish("staged"),
    Use("dir"),  # remove old backups
    Close("dir"),
    Out(),
)


def test_the_backup_sketch_is_accepted():
    assert_safe(expand(BACKUP))


def test_failed_publish_abandons_the_staged_file_then_the_directory():
    node = expand(BACKUP)
    while not isinstance(node, CPublish):
        node = node.ok
    assert isinstance(node.err, CAbandon) and node.err.handle == "staged"
    assert isinstance(node.err.next, CAbandon) and node.err.next.handle == "dir"


@pytest.mark.parametrize(
    "block",
    [
        pytest.param((Acquire("a"), Out()), id="out while holding a handle"),
        pytest.param((Acquire("a"), Close("a"), Use("a"), Fail()), id="use after close"),
        pytest.param((Acquire("a"), Close("a"), Close("a"), Out()), id="close twice"),
        pytest.param((Acquire("a"), Acquire("a"), Fail()), id="acquire while held"),
        pytest.param((Acquire("a"),), id="block that does not exit"),
        pytest.param((Acquire("a", on_failure=()), Fail()), id="handler that does not exit"),
        pytest.param((Loop((Acquire("a"),)), Fail()), id="loop that accumulates handles"),
        pytest.param(
            (Acquire("a"), If((Close("a"),), ()), Fail()),
            id="branches that disagree on what is held",
        ),
        pytest.param(
            (Acquire("a"), Block((Close("a"), Out())), Out()),
            id="nested block consuming an outer handle",
        ),
    ],
)
def test_rule_breaking_blocks_are_rejected(block):
    with pytest.raises(Rejected):
        expand(block)


def test_a_function_can_create_a_handle_and_return_it():
    create_tag = Call((Acquire("tag"), Out(gives=("tag",))))
    assert_safe(expand((create_tag, Publish("tag"), Out())))


def test_a_function_that_fails_can_give_its_argument_back_for_the_caller_to_abandon():
    give_back = (Fail(gives=("tag",)),)
    push = Call((Use("tag", on_failure=give_back),) + give_back, takes=("tag",))
    core = expand((Acquire("tag"), push, Out()))
    handler = core.ok.err  # acquire succeeded, then the use inside push failed
    assert isinstance(handler, CAbandon) and handler.handle == "tag"
    assert_safe(core)


@pytest.mark.parametrize(
    "block",
    [
        pytest.param((Acquire("a"), Out(gives=("a",))), id="outermost block moving a handle out"),
        pytest.param(
            (Acquire("a"), Acquire("b"), Call((Close("a"), Out()), takes=("a",)), Fail()),
            id="passing a handle that is not the newest",
        ),
        pytest.param(
            (Call((Acquire("a"), If((Out(gives=("a",)),), (Close("a"), Out()))),), Fail()),
            id="exits of one call moving different handles",
        ),
        pytest.param(
            (Acquire("a"), Block((Acquire("b"), Out(gives=("b",)))), Fail()),
            id="plain nested block moving a handle out",
        ),
    ],
)
def test_rule_breaking_moves_are_rejected(block):
    with pytest.raises(Rejected):
        expand(block)


def test_nested_block_may_borrow_an_outer_handle_and_fail_without_abandoning_it():
    block = (
        Acquire("a"),
        Block((Use("a"), Acquire("b"), Fail())),
        Close("a"),
        Out(),
    )
    assert_safe(expand(block))
