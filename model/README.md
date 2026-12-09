# Models

Two small Python models that test claims of the design by running them on
randomly generated programs. They are tests, not proofs.

| Model | Claim tested | Stated in |
|---|---|---|
| `handles.py` | A block with the two exits `out` and `fail` is only surface syntax, and expands into a program with nothing but sequencing, case analysis and linear handles. | [design note](../docs/design-notes.md) |
| `rerun.py` | A script accepted by the footprint rule can be killed and started again any number of times and still ends as one uninterrupted run does. | [rerun-safety proposal](../docs/rerun-safety.md) |

## Run them

Requires Python 3.10 or later.

```
python3 -m venv .venv
.venv/bin/pip install pytest hypothesis
.venv/bin/python -m pytest model
```

Expected result: `59 passed`, in about a minute. Most of that time is the
handle model.

## The handle model

`handles.py` has three parts.

- `expand(block)` applies the surface rules and turns a block into a core
  program. It raises `Rejected` for a block that breaks a rule.
- `check_linear(core)` checks that every path through a core program consumes
  each handle it acquired exactly once.
- `run(core, rng)` executes a core program with random failures, branches and
  loop counts. It raises `Violation` if a handle is used while not open,
  opened twice, left open at the end, or abandoned while a handle acquired
  after it is still open.

The last two know nothing about the surface rules, so they judge `expand`
independently.

`test_handles.py` then tests:

| Test | What it establishes |
|---|---|
| accepted blocks expand to safe linear programs | The claim. Any block `expand` accepts passes `check_linear` and 25 random runs. |
| blocks built by following the rules are accepted | The rules are not stricter than intended. |
| switching off a rule lets an unsafe block through | The model has teeth: for each of three rules, removing it lets random search find an unsafe block. |
| passing an older handle breaks abandon order | The same for a fourth rule, with the unsafe block written out because random search did not find it. |
| failing with the newest handle breaks abandon order | The same for a fifth rule. Random search missed this one while the rule did not exist; it was found while writing the rules for calls in Lean. |
| the examples | The backup sketch is accepted and abandons in the right order; a function can return a new handle or give its argument back; thirteen rule-breaking blocks are rejected. |

### The surface rules as modelled

- `out` and `fail` may each move some of the block's handles to its caller.
- `out` requires that the block holds no other handle of its own.
- `fail` abandons the block's other handles, newest first.
- A call may be passed only the caller's newest handles. Otherwise the callee
  could abandon a handle older than ones the caller still holds.
- `fail` may move only the block's oldest handles. Otherwise it abandons a
  handle and hands a newer one to the caller, which may abandon it second.
- All `out`s of one call move the same handles, and so do all its `fail`s.
- A handle given back keeps its place in the order; a new one is the newest.
- A failed `Publish` returns the handle; a failed `Close` does not.
- A failure handler must end with `out` or `fail`.
- The two arms of an `if` must end holding the same handles in the same order.
- A loop body must end holding what it started with.
- A nested block may borrow handles of the enclosing block but not consume
  them, and its `fail` abandons only its own.

### What it does not cover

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

## The rerun model

The world is a mapping from resource names to values. A script is a tuple of
steps that stand for kinds of shell command: overwrite, remove, copy, rename,
create, append, ensure, check, and a guard `Unless(name, body)` that runs its
body only when `name` does not exist. Each step states what it reads and
writes.

`rerun.py` has four parts.

- `is_rerun_safe(script, start)` is the definition, made executable. It
  tries every way of killing the script once or twice, between steps and
  inside them, then runs it to the end and compares the world with that of
  one uninterrupted run. A kill inside a step that is not atomic leaves a
  torn value in what the step writes.
- `naive_rule(script)` accepts a script when every step is idempotent on its
  own.
- `footprint_problems(script)` is the rule of the proposal. It returns the
  reasons a script is rejected, or an empty list.
- `is_restartable(plan, apply, state)` is for scripts that read some state
  and then change it. It checks that stopping after any prefix of a plan and
  planning again ends in the same state.

`is_rerun_safe` knows nothing about either rule, so it judges them
independently.

`test_rerun.py` then tests:

| Test | What it establishes |
|---|---|
| a script of idempotent steps can be unsafe | The naive rule is unsound. Random search finds a script it accepts that a kill between steps breaks. Two short ones are written out. |
| scripts the footprint rule accepts are safe to rerun | The claim, on 5,000 random scripts of up to five steps. |
| each part of the footprint rule is needed | For each of the rule's seven conditions, a script that is unsafe and that the rule accepts once the condition is dropped. |
| accepted and safe; rejected and unsafe | Seven idioms the rule accepts and eight scripts it rejects, each confirmed by running. |
| the rule turns away some safe scripts | The rule is sufficient and not necessary. |
| the release sketch | As written it is rejected and unsafe. An ensure alone does not repair it. |
| the backup and release plans | The plan taken from each sketch is not restartable, and a corrected plan is. |

### What it does not cover

- Loops, and branching other than the guard.
- Handles, `fail` exits and abandon actions.
- A world that anything else writes to.
- Resources that overlap or alias. Every name is a separate resource.
- The claim for all scripts. The search is random and the scripts are short.
