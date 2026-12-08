# The handle form as a theorem

Status: two statements, both written in Lean. The first, for blocks that keep
their handles to themselves, is in
[proof/Proof/Handles.lean](../proof/Proof/Handles.lean) and is **proved**;
`#print axioms` lists only `propext`, one of Lean's standard axioms. The
second, for blocks that call each other and move handles, is in
[proof/Proof/Calls.lean](../proof/Proof/Calls.lean) and is also **proved**.
Both files build with Lean 4.36.0. For the second, `#print axioms` lists
Lean's three standard axioms, `propext`, `Classical.choice` and
`Quot.sound`; the last two come from a library lemma about removing an
element from a joined list, not from anything in the proof.

The [design note](design-notes.md) gives a block two exits, `out` and `fail`,
and claims they are only surface syntax: a block expands into a plain program
in which each `fail` has become explicit abandon calls, and that program
releases every handle. This page says what that means exactly, first for
blocks without calls and then with them. Loops are not covered.

## An example

The backup script of [sketch 1](sketches/01-rotate-backups.md) holds two
handles, the backup directory and a staged file inside it. Written as a
block, with what each step does to the handles held:

| Step | On success | On failure |
|---|---|---|
| open the directory | holds the directory | holds nothing, `fail` |
| list it | no change | `fail` |
| stage a new file | also holds the file | `fail` |
| fill the file from `tar` | no change | `fail` |
| publish the file | the file is gone | the file comes back, `fail` |
| remove the old backups | no change | `fail` |
| close the directory | the directory is gone | the directory is gone, `fail` |
| `out` | | |

Every `fail` is the same word in the block. In the expansion each one is
different, because it is replaced by one abandon for each handle held at
that point, newest first:

| `fail` after a failed | Becomes |
|---|---|
| open | nothing |
| list | abandon the directory |
| stage | abandon the directory |
| `tar` | abandon the file, then the directory |
| publish | abandon the file, then the directory |
| remove | abandon the directory |
| close | nothing |

The Lean file checks that the block is accepted and runs its expansion for
four cases: all steps succeed, `tar` fails, publishing fails, closing fails.
Each run ends clean.

## The parts

**Blocks.** A block is a first step and what follows it. The steps are
`acquire`, `use`, `close` and `publish` on a named handle, each with a
handler block for failure, and a two-way `branch`. A block ends with `out`
or `fail`. The four operations differ in what happens to the handle:

| Operation | On success | On failure |
|---|---|---|
| `acquire` | a new handle is held | nothing was acquired |
| `use` | still held | still held |
| `close` | gone | gone |
| `publish` | gone | comes back, still held |

**The surface rules** (`accepts`) follow the handles held, newest first. A
handle may be acquired only if it is not held, and used, closed or published
only if it is. `out` requires that nothing is held. `fail` is always allowed.

**The expansion** (`expand`) follows the same list and rewrites each `fail`
into abandons of what is held there. Nothing else changes.

**The judge** (`run`) executes a plain program. It is given a list of
choices, saying which operations fail and which way each branch goes, and it
keeps its own record of which handles are open. It knows nothing about
blocks or their rules. A run ends in one of four ways:

| Verdict | Meaning |
|---|---|
| `clean` | Every handle acquired has been released. |
| `leaked` | The program ended while holding a handle. |
| `misused h` | Handle `h` was used, closed or published while not held, or acquired while held. |
| `outOfOrder h` | Handle `h` was abandoned while a newer one was still held. |

## The statement

> If the surface rules accept a block, then every run of its expansion ends
> `clean`, whichever operations fail and whichever way the branches go.

```lean
theorem accepted_blocks_run_clean (b : Block) (ok : accepts [] b = true)
    (choices : List Bool) : run choices [] (expand [] b) = .clean
```

So for an accepted block no handle is leaked, none is touched while not
held, and abandons go newest first, on every path.

The file also shows that the rules are needed and that the judge can tell.
Three blocks each break one rule. None is accepted, and the run of each
expansion ends badly:

| Block | Rule broken | Verdict |
|---|---|---|
| acquires a directory, then `out` | `out` while holding a handle | `leaked` |
| publishes a file, then uses it | use of a handle not held | `misused` |
| treats a failed publish as if the file were gone | `out` in a handler while the file is held again | `leaked` |

## Calls that move handles

A block can use another block as a function, pass it handles, and receive
handles from either exit. The design note has two uses in mind: a function
that returns a handle it created, and a function that gives its argument
back when it fails.

The plain programs and the judge stay exactly as above. A call leaves no
trace in the plain program: the function's steps are written out in place,
and each of its exits continues with what the caller does next. What changes
is the surface rules. They now follow who owns what, block by block, while
the judge still sees one list of open handles. So the two no longer keep the
same books, and the statement has something to catch.

**A call** names the handles it passes and the function's exit contract:
the handles `out` gives the caller and the handles `fail` gives the caller.
The function owns what it was passed and what it acquires. It may borrow the
other handles of its caller but not close, publish or abandon them.

**Three rules** are about moving handles.

| Rule | Without it |
|---|---|
| `out` moves exactly what the contract says, and the block owns nothing else. | A function returns owning a handle the caller never learns of. It leaks. |
| A call may be passed only the caller's newest handles. | The function fails and abandons a handle older than one its caller still holds. |
| `fail` may give back only the block's oldest handles: everything it abandons is newer than everything it gives. | The function abandons a handle and gives a newer one to its caller, which abandons it second. |

The third rule is new. The Python model did not have it, and accepted this
function:

    acquire a   (if that fails, leave by out)
    acquire b   (if that fails, close a and leave by out)
    fail, giving b to the caller

Its expansion abandons `a` while the newer `b` is open, and the caller's
handler abandons `b` afterwards. Three thousand random blocks per test run
had not produced it. It turned up when the rules had to be written down
exactly for this file. The model now has the rule and this function as a
test.

### The statement

> If the surface rules accept a script, then every run of its expansion ends
> `clean`, whichever operations fail and whichever way the branches go.

```lean
theorem accepted_scripts_run_clean (b : Block) (ok : acceptsScript b = true)
    (choices : List Bool) : run choices [] (expandScript b) = .clean
```

`clean` now says more than it did. The judge allows an abandon only of the
newest open handle, so the statement includes: a handle is abandoned only
when no handle acquired after it is still open, across callers and callees.

The Lean file works three accepted scripts: the backup script with staging
moved into a function that returns the file, a function that gives the file
back when publishing fails, and a nested block. It also has four scripts
that each break one rule about moving handles. None is accepted, and the
judge's verdicts are `outOfOrder`, `outOfOrder`, `leaked` and `misused`.

Before any proof, a Python copy of the three functions ran 250,000 accepted
random scripts, half of them with calls that move handles, and found no run
that was not clean. With either of the last two rules removed it found one
within three thousand scripts.

## What the statements do not say

- **Loops are missing.** [model/handles.py](../model/handles.py) has them,
  with the rule that a loop body ends holding what it started with. A nested
  block needs no form of its own: it is a call that moves nothing.
- **Programs are trees.** What follows a call is copied once for each exit of
  the function, so an expansion can be exponentially larger than its script.
  The model shares continuations instead. This does not affect the
  statement, only how far the expansion is from something to compile to.
- **A contract fixes an order.** A function's contract lists the handles each
  exit gives, newest first, and every `out` must match it exactly. The model
  only asks that all `out`s give the same set.
- **The first proof is bookkeeping.** Without calls, `accepts`, `expand` and
  `run` all keep the list of handles held in the same way, and abandon order
  cannot go wrong by construction. That proof shows the three agree and
  little more. The statement with calls is the one with content.
- **Which operations consume a handle is taken as given.** A mistake made the
  same way in the rules and in the judge, such as the wrong answer to "is
  the handle gone after a failed close", would not be caught. In the design
  that answer comes from each operation's declaration.
- **Handles carry no data.** A handle is a name. The plain program is not
  typed, and nothing says what an operation computes.
- **Abandoning always releases.** In the design an abandon can itself fail,
  and its failure is reported beside the cause. Here it has no outcome.
- **Nothing is said about the world.** As in the [core
  calculus](core-calculus.md), a clean run means the script kept its own
  books, not that the directory on disk is in a good state.

## What would come next

1. Prove the statement without calls. Done: by induction on the block, for
   any list of handles held on entry (`run_expand`), with `fail` handled by
   a lemma that abandoning everything held ends clean (`run_abandonAll`).
2. Compile `Calls.lean` and prove the statement with calls. Done: by
   induction on the block (`run_expand`), for any handles owned and any
   older handles around, given that both exits continue cleanly with what
   the contract gives; a call is the body's case of the same lemma, with the
   caller's `rest` and `onFail` as its exits.
3. Add loops.
