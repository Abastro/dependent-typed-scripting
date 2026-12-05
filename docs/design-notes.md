# Design notes

Status: design study. Nothing here is implemented. Sections marked *open* are undecided.

## Goal

A scripting language with dependent types whose static guarantees are adjustable.
Brevity is not a goal. Predictable checking and an honest account of what was
actually verified are.

Target uses, in order:

1. Shell-style automation.
2. Configuration, as the total and effect-free subset of the same language.

## Core idea: a ledger of how each obligation was discharged

Every proof obligation is discharged in one explicit mode:

| Mode     | Sound if execution continues | Can stop the run |
|----------|------------------------------|------------------|
| proved   | yes                          | no               |
| solved (SMT) | yes, trusting the solver | no               |
| parsed   | yes                          | yes              |
| tested   | no                           | no               |
| assumed  | no                           | no               |

Two axes are deliberately separate: *soundness* (does the property really hold
past this point) and *abort-freedom* (can a deferred check stop the run here).

Each discharge that is not a proof is recorded as an axiom tagged with its mode.
The report for a definition is its transitive axiom set grouped by mode, in the
manner of Lean's axiom tracking. The ledger lives outside the types: there is no
`Checked P` modality, so tightening a policy never changes a signature.

A **policy** is a predicate on that axiom set, set per module or region.
Examples: "no unsound axioms", "no assumed axioms except external command
declarations", "this region is abort-free".

## Parse, don't validate

The "parsed" mode is the only way evidence arises at runtime. There is no
boolean check whose result is later trusted. A parser consumes less-structured
input and returns a value whose type carries the evidence, or fails. Failure is
an effect (`Abort`, or an explicit result type), which is what makes
abort-freedom a checkable property of a region.

Consequences:

- Arguments, environment, configuration files and command output all enter
  through parsers. The typed interior never rechecks.
- Validate-then-act is expressible as a policy: all `Abort` effects precede the
  first destructive effect. This holds only for facts the script owns once read.

## The outside world

The filesystem and other processes change at any time, so facts about them are
never evidence. In particular there is no `exists p` proposition feeding a later
action.

- Operations are attempted and return a result. The error type depends on the
  operation; a policy may require each case to be handled.
- Stable things are handles, not paths. Invariants attach to a held descriptor.
  Linear or quantitative typing ensures a handle is closed or committed once.
- Atomic operations (exclusive create, write to temporary then rename) are the
  default way to write in the standard library.

## External commands

Commands such as `git` or `rsync` get declared interfaces, comparable to
TypeScript declaration files: which flags exist, how the output type depends on
the flags, what each exit code means. Output is parsed, not trusted. The
declarations themselves are axioms of mode "assumed", so the ledger shows how
much of a script rests on them.

## Configuration

A configuration is a term in the total, effect-free fragment. Its schema is a
dependent record type, so a script consuming it receives the evidence along with
the data. Comparison points: Dhall, Nickel, CUE.

## Prior art

- Dependent languages: Idris 2 (quantities, totality flags), Lean 4, Agda.
- Automated refinement: F*, Liquid Haskell, Dafny.
- Gradual dependent types: Eremondi, Tanter and Garcia; GCIC and its
  "fire triangle" (normalization, graduality and conservativity cannot all hold).
- Programming and logical fragments side by side: Zombie / Trellys.
- Hybrid checking: Sage. Contracts for configuration: Nickel.

## Open questions

- Failure handling: exhaustive error handling only, or tracked compensation so a
  script can state what the world looks like after a partial failure?
- Interactive shell use, or script files only?
- Typed pipelines and streaming: first design or later?
- Totality: how the partial scripting fragment and the total fragment meet, and
  whether type checking may diverge or uses fuel.
- Erasure of proofs at runtime (quantities as in Idris 2?).
- Is there a full gradual unknown type, or only deferred obligations?
