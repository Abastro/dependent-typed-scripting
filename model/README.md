# Handle-form model

A small Python model that tests one claim of the
[design note](../docs/design-notes.md): a block with the two exits `out` and
`fail` is only surface syntax, and expands into a program with nothing but
sequencing, case analysis and linear handles.

It is a test, not a proof. It checks the claim on randomly generated blocks.

## Run it

Requires Python 3.10 or later.

```
python3 -m venv .venv
.venv/bin/pip install pytest hypothesis
.venv/bin/python -m pytest model
```

Expected result: `24 passed`, in about 35 seconds.

## What it checks

`handles.py` has three parts.

- `expand(block)` applies the surface rules and turns a block into a core
  program. It raises `Rejected` for a block that breaks a rule.
- `check_linear(core)` checks that every path through a core program consumes
  each handle it acquired exactly once.
- `run(core, rng)` executes a core program with random failures, branches and
  loop counts. It raises `Violation` if a handle is used while not open,
  opened twice, left open at the end, or abandoned out of order.

The last two know nothing about the surface rules, so they judge `expand`
independently.

`test_handles.py` then tests:

| Test | What it establishes |
|---|---|
| accepted blocks expand to safe linear programs | The claim. Any block `expand` accepts passes `check_linear` and 25 random runs. |
| blocks built by following the rules are accepted | The rules are not stricter than intended. |
| switching off a rule lets an unsafe block through | The model has teeth: for each of three rules, removing it lets random search find an unsafe block. |
| passing an older handle breaks abandon order | The same for a fourth rule, with the unsafe block written out because random search did not find it. |
| the examples | The backup sketch is accepted and abandons in the right order; a function can return a new handle or give its argument back; thirteen rule-breaking blocks are rejected. |

## The surface rules as modelled

- `out` and `fail` may each move some of the block's handles to its caller.
- `out` requires that the block holds no other handle of its own.
- `fail` abandons the block's other handles, newest first.
- A call may be passed only the caller's newest handles. Otherwise the callee
  could abandon a handle older than ones the caller still holds.
- All `out`s of one call move the same handles, and so do all its `fail`s.
- A handle given back keeps its place in the order; a new one is the newest.
- A failed `Publish` returns the handle; a failed `Close` does not.
- A failure handler must end with `out` or `fail`.
- The two arms of an `if` must end holding the same handles in the same order.
- A loop body must end holding what it started with.
- A nested block may borrow handles of the enclosing block but not consume
  them, and its `fail` abandons only its own.

## What it does not cover

- Handles stored inside data, or captured by a function passed as an
  argument.
- One handle depending on another, such as a staged file on its directory.
  The model only checks the order of abandon calls, not that explicit closes
  respect such a dependency.
- Values, types and evidence. The sketches suggest they do not affect how
  handles are released; the model takes that on trust.
- Signals and process death.
- The claim for all blocks. Random testing can miss a case that a mechanised
  proof of the expansion would not.
