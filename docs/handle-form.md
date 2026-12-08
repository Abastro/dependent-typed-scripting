# The handle form as a theorem

Status: the definitions, the statement and the examples are written in Lean
in [proof/Proof/Handles.lean](../proof/Proof/Handles.lean), which builds with
Lean 4.36.0. The theorem is **proved**, and `#print axioms` lists only
`propext`, one of Lean's standard axioms.

The [design note](design-notes.md) gives a block two exits, `out` and `fail`,
and claims they are only surface syntax: a block expands into a plain program
in which each `fail` has become explicit abandon calls, and that program
releases every handle. This page says what that means exactly for the
simplest blocks, the ones without loops, nested blocks or calls.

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

## What the statement does not say

- **It covers less than the Python model.** [model/handles.py](../model/handles.py)
  also has loops, nested blocks, function calls that move handles in and
  out, and a core with shared continuations. Those are where the model found
  its real rules, such as "a call may be passed only the caller's newest
  handles". None of that is stated in Lean yet.
- **The proof is bookkeeping.** `accepts`, `expand` and `run` all keep the
  list of handles held in the same way: add on acquire, remove on close and
  on a successful publish. The proof shows that the three agree, and it is
  two short inductions. So a mistake made the same way in all three, such as
  the wrong answer to "is the handle gone after a failed close", would not
  be caught. Which operations consume a handle, and when, is taken as given
  here. In the design it comes from each operation's declaration.
- **Abandon order cannot go wrong in this fragment.** `fail` abandons what
  the block holds in the order the block holds it, so the verdict
  `outOfOrder` is out of reach by construction. The newest-first rule only
  has something to forbid once a call can take some handles away from its
  caller, which is item 2 below.
- **Handles carry no data.** A handle is a name. The plain program is not
  typed, and nothing says what an operation computes.
- **Abandoning always releases.** In the design an abandon can itself fail,
  and its failure is reported beside the cause. Here it has no outcome.
- **Nothing is said about the world.** As in the [core
  calculus](core-calculus.md), a clean run means the script kept its own
  books, not that the directory on disk is in a good state.

## What would come next

1. Compile the file and prove the statement. Done: by induction on the
   block, for any list of handles held on entry (`run_expand`), with `fail`
   handled by a lemma that abandoning everything held ends clean
   (`run_abandonAll`).
2. Add calls that move handles, with the newest-handles rule, since that is
   the rule the model had to discover.
3. Add loops and nested blocks.
