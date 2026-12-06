# Design direction: a ledger of discharge modes

Status: design study. Nothing is implemented or prototyped, so every claim
below about how the design behaves is an expectation, not a result.

Reader: the project author, and anyone joining later who was not in the
discussion. The decision is whether to take this direction as the basis of the
study. It is cheap to reverse: no code depends on it yet.

## Summary

Shell scripts fail in ways a type checker could catch, but the languages that
could catch them demand full proof or give no account of what was left
unproved. The proposal is a dependently typed scripting language in which every
proof obligation is discharged in one named mode (proved, solved, parsed,
tested or assumed), each non-proof is recorded as an axiom, and a policy per
module states which axioms are acceptable. The cost is a new language with a
dependent core, an effect discipline and hand-written declarations for external
commands, and scripts that are longer than their shell equivalents.

## Problem

A shell script typically fails late and partway: an argument is malformed, a
command's output is not what the script assumed, an exit code is ignored, and
the run stops after it has already changed things. Nothing states in advance
which of these can happen.

Existing tools sit at two ends. Shells and dynamic scripting languages check
almost nothing before running. Dependently typed languages can state the
properties, but a script author who cannot or will not prove an obligation has
only an escape hatch, and the result does not say how much rests on escape
hatches or of what kind.

There is no evidence for this beyond the author's and the common experience of
writing shell scripts. No survey of script failures has been done for this
study.

## Goals

A design meets the goals if:

1. A property of a script can be stated in its types and left unproved, and the
   script still runs.
2. For any definition, the tool can list every obligation that was not proved
   and how it was discharged instead.
3. A module can reject, at check time, definitions whose list violates a stated
   policy.
4. Tightening a policy does not require changing type signatures.
5. Type checking is predictable: a failure points at an obligation the author
   can read, not at a solver timeout.
6. Configuration is expressible in a subset that always terminates and has no
   effects.

Target uses, in order: shell-style automation, then configuration.

Out of scope: brevity; competing with shells for interactive one-liners;
proving that operations on the outside world succeed; performance.

## Why facts about the outside world are not evidence

The obvious way to make a script safe is to check the world first (does the
file exist, is the directory empty) and carry the answer as evidence. This
fails: other processes change the filesystem between the check and the use, so
the evidence can be false when it is consumed. The design therefore never
treats a fact about the outside world as a proposition.

What replaces it:

- An operation is attempted and returns a result. The error type depends on the
  operation, and a policy may require each case to be handled.
- A held handle (an open file or directory descriptor) is a value, and
  invariants attach to it rather than to a path. Linear or quantitative typing
  ensures it is closed or committed once.
- The standard library writes through atomic operations by default: exclusive
  create, and write to a temporary file then rename.

## Design

### Discharge modes

Every obligation is discharged in exactly one mode.

| Mode    | Holds if execution continues | Can stop the run |
|---------|------------------------------|------------------|
| proved  | yes                          | no               |
| solved  | yes, if the solver is trusted | no              |
| parsed  | yes                          | yes              |
| tested  | not guaranteed               | no               |
| assumed | not guaranteed               | no               |

The two columns are separate properties. A policy can constrain soundness ("no
tested or assumed axioms") independently of abort-freedom ("no parsed
obligations in this region").

### Parsed evidence

"Parsed" is the only mode that produces evidence at runtime, and it follows the
rule *parse, don't validate*. There is no boolean check whose result is trusted
later. A parser takes less-structured input and returns a value whose type
carries the evidence, or fails. Arguments, environment variables, configuration
files and command output all enter this way, and the typed interior does not
recheck them.

Parser failure is an effect. That makes abort-freedom a checkable property of a
region, and lets a policy require that every possible abort precedes the first
destructive effect. This ordering guarantee covers only data the script owns
once read. It says nothing about whether the destructive operations themselves
succeed.

### The ledger

Each discharge other than "proved" is recorded as an axiom tagged with its
mode. The ledger of a definition is the set of axioms it depends on,
transitively, grouped by mode. A policy is a predicate on that set, attached to
a module or region.

The ledger is kept outside the types. The alternative, a modality such as
`Checked P` distinct from `P`, would put the mode in every signature that
mentions the property, so tightening a policy would mean rewriting signatures.
That breaks goal 4. What the ledger gives up is that a function cannot demand,
in its own type, that an argument's evidence was proved; only a policy can.

### External commands

A command such as `git` gets a declared interface: which flags exist, how the
output type depends on the flags, what each exit code means. Its output is
parsed. The declaration itself is an axiom of mode "assumed", so the ledger
shows how much of a script rests on declarations nobody verified.

### Configuration

A configuration is a term in the total, effect-free fragment. Its schema is a
dependent record type, so a script that loads it receives the evidence with the
data.

### Example

Illustrative only; no syntax is decided.

```
deploy : (target : Host) -> (cfg : Config) -> {port cfg < 65536} -> Script Unit

main = do
  cfg  <- parse Config (readFile "deploy.cfg")   -- parsed: may abort here
  host <- parse Host (arg 0)                     -- parsed: may abort here
  deploy host cfg                                -- obligation met by the Config parser
```

Ledger of `main`: two parsed axioms, plus the assumed declarations of whatever
commands `deploy` runs. Under the policy "aborts precede destructive effects",
`main` checks only if both parsers run before `deploy`'s first write.

### What is fixed and what is not

Hard to change once built: keeping the ledger outside the types, and modelling
parser failure as an effect, because the policy language is defined in terms of
both. Easy to change: the set of modes, the policy syntax, the standard
library, and which commands have declarations.

## Alternatives

**Do nothing: use an existing dependently typed language for scripts.** Lean 4
and Idris 2 can run scripts, and Lean reports which axioms a definition uses,
which covers part of goal 2. They lack a parsed mode tied to an effect, modes
finer than "axiom", and policies checked per module, so goals 1 and 3 are met
only by convention. This is the strongest alternative, and a library or
front-end on one of them may be the right way to build the proposal rather than
a rival to it.

**Gradual dependent types.** An unknown type is allowed anywhere and missing
evidence becomes a runtime cast. This meets goal 1 with the least annotation.
It loses on goal 2, because imprecision spreads through inference instead of
sitting at named obligations, and on goal 5: the published results show that
normalization, full graduality and conservativity over the underlying theory
cannot all hold together.

**Refinement types with an SMT solver only.** Light annotations and much
automation. Fails goal 5: failures surface as solver timeouts or unhelpful
counterexamples, and small edits can flip a check. The proposal keeps the
solver as one mode instead of the foundation.

**A shell with simple types and a linter.** Cheap and already available.
Cannot state properties that depend on values, such as an output type that
depends on a flag, so goal 1 is out of reach.

Compared with these, the proposal gives up brevity, the maturity and libraries
of an existing language, and the convenience of inferred imprecision.

## Risks and open questions

- **Command declarations are a large hand-written, unverified surface.** If
  most of a ledger is assumed declarations, the report says little. Settled by
  writing declarations for a few real commands and seeing how much they can be
  checked against actual output by tests.
- **Failure handling depth.** Either exhaustive error handling only, or tracked
  compensation so a script can state what the world looks like after failing
  partway. Settled by sketching three real scripts both ways and comparing what
  the extra tracking buys.
- **How the partial and total fragments meet.** Scripts need general recursion;
  types need terminating computation. Settled by choosing a known scheme and
  checking the example scripts against it.
- **Whether type checking may diverge.** Fuel or a termination requirement on
  type-level terms. Depends on the previous item.
- **Proof erasure at runtime.** Needed so evidence costs nothing when run.
  Settled by choosing an erasure scheme with the core calculus.
- **Unknown type or deferred obligations only.** The proposal assumes the
  latter. Revisit if the example scripts need too many annotations.
- **Interactive shell use.** Assumed out of scope; revisit if scripts alone do
  not justify the language.
- **Typed pipelines and streaming.** Unaddressed. Needs its own note.

## Prior art

See [prior-art.md](prior-art.md) for the literature search, with citations.
Its section 7 lists changes it suggests for this note; none has been applied
yet. Its section 8 lists what is still unread after three rounds.

The search found no system that combines discharge modes, a transitive ledger
and a per-module policy, but each ingredient has a precedent. The nearest are
SPARK/GNATprove with explicit assumptions, Verus `--no-cheating` with trusted
regions, Agda `--safe` with its infective and coinfective options, Christakis,
Müller and Wüstholz's explicit assumptions (FM 2012), and proof-dependency
tracking for Viper and Gobra (Brugger et al., 2026).
Lean users have discussed a `sorry` carrying a confidence value, but nothing
was built.

The "fire triangle" cited under Alternatives is the gradual-types theorem of
Lennon-Bertrand et al. (TOPLAS 2022). Pédrot and Tabareau use the same name
for a different result about effects in dependent type theory (POPL 2020).
