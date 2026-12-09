# The goal as a theorem

Status: the definitions and the statement are written in Lean in
[proof/Proof/Core.lean](../proof/Proof/Core.lean), which builds with Lean
4.36.0. The main theorem is **proved**, and so are three smaller results
that follow from it. Asked which axioms the main theorem rests on, Lean lists
only `propext`, one of its standard axioms, so no step of the proof is taken
on trust.

The [design note](design-notes.md) sets one goal: a checked script goes wrong
only in ways it lists. This page says what that means exactly, for a language
small enough to read in one sitting, and proves that the language meets it.

## The calculus

There is one piece of evidence, "this number is positive". It stands for
every property a real script would track. One operation needs it: `div`,
which divides by a positive number.

A program can come by the evidence in three ways. They are the options the
design gives an author.

| Form | What it does | Which option |
|---|---|---|
| `tryParse n` | Checks `n` and returns the answer as data: no, or yes with the evidence. | Handle, as a case. |
| `parse n` | Checks `n`. If the check fails, the run is rejected. | Handle, as a typed rejection. |
| `assumed l n` | Does not check. Records ledger entry `l`. | Assume. |

The rest is plumbing: numbers, `let`, two-way choices with `caseOf`, and
`run k`, which attempts operation `k` on the outside world. The outcome of
`run` is always data, a failure code or an output, so the program has to
take it apart with `caseOf` before it can use the output.

The world is a function from operations to outcomes. The theorem holds for
every such function, so a program knows nothing about the world in advance.

## How a run can end

| Ending | Meaning |
|---|---|
| a value | The run finished. A failed world operation ends here too, because its failure is data the program handled. |
| `rejected` | A `parse` turned its input down. |
| `wrong l` | A `div` relied on entry `l`, and the number `l` vouched for was zero. |
| `stuck` | No rule applies. This is undefined behaviour. |

To report `wrong l` and not merely crash, a positive number remembers at run
time where its evidence came from. The design erases that information. It is
kept in the model only so that the entry at fault can be named.

## What a program lists

Two things are read off the program text before it runs.

- Its **ledger**: the entries of every `assumed` in it.
- Whether it **may reject**: whether it contains a `parse`.

## The statement

> If the checker accepts a program, then in every world its run ends in one
> of three ways: with a value of the program's type; with `rejected`, and
> then the program contains a `parse`; or with `wrong l`, and then `l` is in
> the program's ledger. It never ends `stuck`.

In Lean:

```lean
def Listed (e : Expr) (τ : Ty) : Result → Prop
  | .val v => ValOk (ledger e) v τ
  | .rejected => mayReject e = true
  | .wrong l => l ∈ ledger e
  | .stuck => False

theorem goes_wrong_only_as_listed (w : World) (e : Expr) (τ : Ty)
    (checked : infer [] e = some τ) : Listed e τ (eval w [] e)
```

Three consequences, proved from it:

- A program with an empty ledger never goes wrong.
- A program without `parse` never rejects.
- A checked program is never stuck.

Together they are the principle "no silent trust" in miniature. A program
that neither assumes nor parses always finishes with a value, whatever the
world does. Every other ending is announced by something visible in the
program.

## One script, three ways

Each script attempts operation 0 and divides 10 by its output.

| Script | Evidence from | Ledger | May reject | Output 5 | Output 0 | Operation fails |
|---|---|---|---|---|---|---|
| `handled` | `tryParse` | empty | no | 2 | 0, by its own case | 0, by its own case |
| `parsed` | `parse` | empty | yes | 2 | `rejected` | 0, by its own case |
| `trusting` | `assumed 7` | 7 | no | 2 | `wrong 7` | 0, by its own case |

The Lean file checks the ledger, the rejection flag and the three outcomes
of each row. The "evidence from" column can be read off the definitions.

## What the statement does not say

- **It is about a model.** Nothing here is about real commands or files.
- **An entry is judged only within a run.** The audit says whether an entry
  vouched for zero in this run, in this world. Entries are not yet claims
  with a meaning of their own, such as "this command prints a positive
  number", that could be tested or reviewed apart from any run.
- **A false entry that is never used goes unnoticed.** A number taken on
  trust may be zero and still count as positive. The run goes wrong only when
  a `div` uses it. The theorem says nothing about entries that are false and
  never relied on.
- **An outcome can still be dropped.** A program may attempt an operation and
  never look at the result. Goal 8 of the design note forbids that, and this
  calculus does not.
- **No handles, phases or loops.** So nothing here is about cleanup, about
  rejecting before acting, or about runs that do not end.
- **Nothing stops the run from outside.** Being killed is not an ending in
  this model.
- **No grades.** Every entry is simply "assumed". The modes solved and tested,
  and policies over them, are not modelled.

## What "an entry turned out false" means

Status of this section: all four results below are **proved** in Lean, and
`#print axioms` lists only `propext` for each. The first and the last both
come from one lemma, `eval_agrees_audit`: for any environment, the run and
its audit agree, or the audit ends earlier on an entry of the program's own
ledger.

The theorem above says that `wrong l` names an entry of the ledger. It does
not say the entry was false. To say that, the Lean file defines a second way
to run a program, the **audit**: every entry is checked at the moment it is
taken on trust, and an entry that vouches for zero ends the run at once. The
design never does this when a script runs. Entries are erased, and an entry
cannot stop a run. The audit exists only to say what erasing them costs.

| Result | In words | Status |
|---|---|---|
| `same_run_or_false_entry` | The ordinary run and its audit are the same run, unless the audit finds a false entry. | proved |
| `wrong_only_if_entry_false` | If a run goes wrong, the audit of that run finds an entry that vouched for zero. | proved, from the first |
| `true_entries_same_run` | If the audit finds no false entry, the ordinary run is the audited run. Erasing the checks changed nothing. | proved, from the first |
| `audit_blames_own_ledger` | The audit of a checked program blames only entries of that program's ledger. | proved, with the main theorem |

The audit also catches what the ordinary run misses. A script that takes zero
as positive under entry 9 and then never divides by it ends normally. Its
audit ends with `wrong 9`.

## What would come next

1. Prove the main theorem. Done: it goes by induction on the program
   (`eval_ends`), generalised from the empty environment to any well-typed
   one and from the program's ledger to any ledger containing it. `#print
   axioms` lists only `propext`.
2. Give entries a meaning apart from the run, such as "this command prints a
   positive number", so that an entry can be judged before anything runs.
3. Join this calculus with the handle form. The handle form is stated on its
   own in [handle-form.md](handle-form.md) and proved for blocks without
   loops. There a handle is only a name, and here there are no handles.
