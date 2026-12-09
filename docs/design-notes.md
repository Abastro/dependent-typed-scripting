# Design direction: no silent trust

Status: design study. Nothing is implemented, so every claim below about how
the design behaves is an expectation, not a result. Two claims have been
tested on executable models ([model/](../model/README.md)). The goal has been
proved for a small calculus ([core-calculus.md](core-calculus.md)), and the
handle form for blocks without loops ([handle-form.md](handle-form.md)). Claims
about other systems rest on [research/prior-art.md](research/prior-art.md), cited here by
section as "PA §n"; that report says which sources were read and which were
not.

Reader: the project author, and anyone joining later who was not in the
discussion. The decision is whether to take this direction as the basis of the
study. It is cheap to reverse: no code depends on it yet.

## Summary

A script depends on things it does not control: its arguments, what a command
prints, the state of the filesystem, and not being stopped half-way. A shell
lets a script rely on all of these without saying so, which is why shell
scripts fail late and part-way with nothing stated in advance.

**The goal** is that a checked script goes wrong only in ways it lists.
Before it runs, a reader can see that list and decide whether to trust the
script. The goal is not a correct script. Correctness depends on the world,
which no checker sees. What a checker can guarantee is that the account is
complete.

**The principle** is no silent trust. Wherever a script depends on something
the checker cannot know, the author does one of two things. They *handle* it,
as a case in the program: a failed operation is a value, and bad input is a
typed rejection. Or they *assume* it, as a named entry in a ledger that
records how far the claim was established. A policy per module states how
much may be assumed. There is no third option, and the language does neither
one implicitly.

The rest of the design is the machinery for those two options. The language
is dependently typed with two fragments, a total one for types, proofs and
configuration and an effectful one for scripts. An obligation that is not
proved is discharged in one of three named modes (solved, tested, assumed),
each recorded as an axiom in the ledger. Evidence about data that arrives at
runtime is not an axiom at all: a checker constructs it, and the possibility
that the checker rejects is an effect. Handles on the outside world are
linear, and a block that holds them has two exits, one that requires
everything to be consumed and one that abandons what is held.

We found no system that combines these parts, but each part has a precedent
(PA §1), so this is a recombination and should be judged as one. The cost is a
new language with a dependent core, an effect discipline, hand-written
declarations for external commands, and scripts longer than their shell
equivalents. The principle makes the list complete. It does not make it short:
a ledger that is mostly assumed entries says little, so the design depends on
good declarations being cheap to write.

## Problem

A shell script typically fails late and partway: an argument is malformed, a
command's output is not what the script assumed, an exit code is ignored, and
the run stops after it has already changed things. Nothing states in advance
which of these can happen.

There is some evidence that this is common. A study of 1.35 million Bash
scripts found ShellCheck findings in most of them, led by unchecked `cd` and
unquoted substitution, and its sample of Bash-specific bugs clusters around
quoting, path assumptions, command options and error handling. Analysis of
Debian maintainer scripts found broken rollback and non-idempotence. For
configuration, studies of real misconfigurations report that a sizeable share
are cross-parameter inconsistencies, which a dependent record can state and a
structural type cannot (PA §4, §5). The limits of this evidence: in the Bash
sample most real bugs were application logic, and no study read measures the
damage from partial failure.

A later survey of practice ([research/shell-practice.md](research/shell-practice.md))
sharpens the limit. Quoting is a lint finding in a fifth of files and about
5% of the real fixes in that sample. In the studies of CI jobs it read, the
leading causes of intermittent failure are remote services, a misconfigured
environment and time limits, and between 2% and 3% of public builds are run
again. The defects this design closes most completely are therefore the best
known ones, not the ones most often fixed. What it leaves open is listed
under "The process boundary" in the risks below.

Existing tools sit at two ends. Shells and dynamic scripting languages check
almost nothing before running. Dependently typed languages can state the
properties and can list the axioms a definition rests on, but they do not
grade those axioms by how the obligation was discharged, and the policies they
enforce are binary flags (PA §1).

## Goals

The goal is that a checked script goes wrong only in ways it lists. A design
meets it if:

1. A property of a script can be stated in its types and left unproved, and the
   script still runs.
2. For any definition, the tool can list every obligation that was not proved
   and how it was discharged instead.
3. A module can reject, at check time, definitions whose list violates a
   declared policy.
4. Tightening a policy about soundness does not require changing type
   signatures.
5. Type checking is predictable: a failure points at an obligation the author
   can read, not at a solver timeout, and no solver runs unless asked.
6. Configuration is expressible in a fragment that always terminates and has
   no effects.
7. Adding the script fragment does not change what is provable in the total
   fragment.
8. An outcome of an operation on the world cannot be dropped: the script does
   not check unless every outcome is given a case.
9. The list is complete. When a checked script fails at run time, the cause
   is a case the script handles, a ledger entry that turned out false, or an
   event this note names as out of scope.

Goals 1 to 4 serve the "assume" side of the principle and goal 8 the "handle"
side. Goal 9 is the claim that the two together leave nothing out. Goals 5 to
7 keep the result usable.

Goal 9 is written out as a theorem about a small calculus in
[core-calculus.md](core-calculus.md) and proved in Lean. That calculus has
the two options and little else, so the result shows the principle is
coherent. It says nothing yet about handles, phases, or anything in the
table below.

Target uses, in order: shell-style automation, then configuration.

Out of scope: brevity; competing with shells for interactive one-liners;
proving that operations on the outside world succeed; behaviour when the
process is killed; performance.

### Where the design still trusts silently

The principle is also the test for what is missing. Each item below is
something a script relies on that the design neither makes it handle nor
records in the ledger, so goal 9 does not yet hold.

| The script silently trusts that | Where this is discussed |
|---|---|
| it is not stopped half-way | "Interruption" and "Partial failure" under risks; [rerun-safety.md](rerun-safety.md) |
| a command returns in time, and a failed step is not worth trying again | "The process boundary" under risks |
| the installed tool is the version its declaration describes | "The process boundary" under risks |
| a command it started ends when the script does | "The process boundary" under risks |
| no second copy of the script is running | "The process boundary" under risks |
| a result that carries no handle was looked at | "The process boundary" under risks; needed for goal 8 |

The evidence for which of these matter most is in
[research/shell-practice.md](research/shell-practice.md). Being stopped is
listed as out of scope above, and it is also the first row here. That is a
contradiction to settle: either the list of out-of-scope events names it
plainly as something every ledger carries, or the rerun proposal is adopted.

## Design

### Two fragments and the seam between them

The **total fragment** has no effects and every definition in it terminates.
Types, proofs, schemas and configurations live here. The **script fragment**
adds effects: abort, operations on the world, and divergence. A script
computation is a value of a computation type; it does not run during type
checking.

The seam rule: a type may mention only terms of the total fragment. A script
computation influences a later type in one way, through the variable bound
when it is sequenced. After `x <- parse ...`, `x` is an ordinary total value
and later types may depend on it.

This rule is what keeps the logic intact. The literature on effects in
dependent type theory shows that letting effectful terms into types forces a
choice between restricting substitution, restricting dependent elimination, or
inconsistency, and that the ways around it are heavy (PA §2). Under the seam
rule the question does not arise, and goal 7 is the property to check. One
published system shows that goal is achievable even with exceptions built into
the theory, at a cost in the layer that reasons about failing terms that this
design avoids by keeping failure in an effect (PA §2).

Three consequences:

- Divergence is an effect, as in F\*. A function with general recursion is a
  script computation and cannot be unfolded in a type. What is given up:
  properties of such a function can only be stated in its return type.
- Top-level and configuration bindings must be total. An effectful top-level
  binding would put an unchecked inhabitant into the typing context.
- An escape hatch that declares a definition total without proof is an
  assumed axiom. It matters for termination of type checking as well as for
  soundness, since the definition then reduces in types.

### Runtime evidence is constructed, not assumed

Data that arrives at runtime (arguments, environment, file contents, command
output) enters through a parser, following *parse, don't validate*. A parser
is built from a checker in the total fragment that either returns the value
together with evidence or rejects, and it is lifted into the abort effect at
the point of use. The evidence is therefore a real proof, erased at runtime.
No axiom is involved.

The checker need not decide the proposition in both directions. It must only
be sound when it accepts, as in the Idris 2 refinement library that is the
nearest precedent for this (PA §5). Its soundness is itself an obligation,
proved once or discharged in another mode like any other. Parsing is eager and
complete: nothing is left unchecked behind laziness.

An earlier version of this note listed "parsed" as a discharge mode beside the
others. It is better described as above, which makes the two properties the
design tracks cleanly separate:

- **Soundness** is about axioms and is recorded in the ledger.
- **Abort-freedom** is about the abort effect and appears in types.

### Discharge modes and the ledger

An obligation is either proved or discharged by an axiom in one of three
modes. The author chooses the mode explicitly at the obligation; nothing is
deferred automatically.

| Mode    | What stands behind it | Ledger entry records |
|---------|-----------------------|----------------------|
| solved  | An SMT solver's answer, not checked by the kernel | solver and version |
| tested  | The proposition's own checker passed on generated cases | generator, case count, seed |
| assumed | The author's word | a reason, and for declarations their source |

If a solver's answer is reconstructed into a proof the kernel checks, the
obligation is proved and has no entry. A solver that fails to answer leaves
the obligation undischarged; that is not a type error with a solver trace, and
the author picks another route. Requiring reconstruction everywhere is not
realistic, since current reconstruction covers only part of what solvers prove
(PA §3).

A tested entry must be derived from the proposition's checker. A claim that
cannot be tested that way is assumed. Lean's `plausible` tactic already closes
a goal after passing tests; what this design adds is recording it as its own
category with its parameters (PA §1, §3).

The **ledger** of a definition is the set of axioms it reaches, transitively,
grouped by mode. It is a set, not a score: the logic gives no way to combine
confidence values. The mode vocabulary is closed, and every form that
introduces an axiom goes through it, so a custom "admit" cannot hide from the
ledger. Ledgers are summarised in module interfaces, so the transitive set is
available without loading the bodies of imports.

A **policy** is a declared predicate on that set, attached to a module or a
region. It constrains the axioms that the module's own definitions reach, so
unsound code in an import is caught where it is used. Examples: "no tested or
assumed axioms", "assumed axioms only for command declarations".

The ledger is kept outside the types. The alternative, a modality such as
`Checked P` distinct from `P`, would put the mode in every signature that
mentions the property, which breaks goal 4. What the ledger gives up is that a
function cannot demand in its own type that an argument's evidence was proved;
only a policy can.

### Where axioms may appear

Axioms have no computational content, so a term that depends on one can get
stuck. The published objection to building on axioms is exactly this (PA §2).
The design answers it in two parts.

At runtime, propositions live in an erased, proof-irrelevant sort. Evidence is
never inspected when a script runs, so an axiom cannot block execution.

During type checking, a type that depends on an axiom-backed equation does not
reduce through it, and the author must transport explicitly. This is a real
cost and is accepted.

One consequence needs stating plainly. If a solved, tested or assumed axiom is
false, the damage is not limited to the property being untrue: transport along
a false equation between types can make a value be used at the wrong type. The
proposal is that the runtime keeps enough tagging for this to surface as a
defined internal error, not undefined behaviour. That is affordable in an
interpreted scripting language and would not be in a compiled systems
language.

### The outside world

Other processes change the filesystem at any time, so a check made now says
nothing reliable about a later use. This is the standard position of secure
coding standards, POSIX and the documentation of several languages; the design
follows their primary mitigation, and is slightly stricter than some of them
in treating world facts as never being evidence (PA §6).

- An operation is attempted and returns its outcome as data. The error type is
  indexed by the operation and its options, with a retry case, a "not
  supported on this filesystem" case and a residual case, because real
  behaviour varies by platform.
- A held handle is a linear value, and invariants attach to it, limited to
  what a descriptor keeps stable. An operation either borrows a handle and
  leaves it held, or consumes it. The result of an operation is a sum whose
  branches carry the handles that still exist; a result type computed from the
  outcome, as in Idris's resource protocols (PA §6), is needed only when a
  handle stays held and changes state in place.
- **No abort while a linear handle is held.** Linear code cannot be unwound
  safely, so the failure of a world operation is always a value, never the
  abort effect. Idris 2 ships this structure (PA §6).
- Writing has two levels, observer-atomic and durable, and the library says
  which each operation gives. Replace, create-only and swap are distinct
  operations. Closing a written handle returns a result.
- Some handles are backed by the operating system, such as a file descriptor.
  Others only model the state of another program, such as a git tag that has
  been created and not yet pushed. A modelled handle is a promise that rests
  on a command declaration, and the two kinds should be distinguishable.

World failure and parser rejection are thus different mechanisms: the first is
data that travels with the resource, the second is the abort effect.

### Leaving a block that holds handles

Handling every failure by hand means releasing every held handle in every
failure branch, which the first sketch showed to be most of a script. So a
handle type declares an **abandon** action, and a block has two exits:

- `out` ends the block normally. It is a type error if a handle acquired in
  the block is still held, so the success path stays linear: a staged file
  must be explicitly published.
- `fail` ends the block with a failure. It runs the abandon action of every
  handle the block still holds, most recently acquired first, attempts all of
  them, and puts their failures in the result beside the cause.

`fail` is a jump to the lexically enclosing block, not an exception. It may
appear only directly in the block, so the set of handles to abandon is known
at each exit. The intended reading is that both exits are surface syntax: a
block expands into a program with only sequencing, sums and linear values, in
which each `fail` has become explicit abandon calls. Expanding the first
sketch by hand bears this out for one script
([expansion](sketches/01-rotate-backups-expansion.md)).

Handles cross function boundaries by the same rules. Either exit may move
handles to the caller in its value, which is how a function returns a handle
it created or gives its argument back on failure. A call may be passed, by
value, only the caller's newest handles, and `fail` may give back only the
block's oldest handles. Both rules keep abandon order newest first across
caller and callee: a handle is abandoned only when no handle acquired after it
is still open. An [executable model](../model/README.md) checks these rules on
randomly generated blocks, with loops, branches, nested blocks and calls. The
rule about `fail` was missing until the rules were written out for a proof
([handle-form.md](handle-form.md)); random testing had not found the block
that needs it.

Each part has a precedent, but no system read combines a checked must-consume
success path with a declared, fallible abandon on failure
([survey](research/linear-resources-and-early-exit.md)). The one calculus with
automatic destructors assumes they cannot fail. The soundness of this form is
therefore an argument of ours and is not proved; see the risks.

Abandon also expresses compensation: a pending local change is a handle whose
abandon action undoes it. That covers only the weakest rung of the ladder for
partial failure, discussed under risks.

### What the script knows about its surroundings

A proof can only be about values the script holds. A script that checks its
surroundings before acting therefore reads them into a snapshot, and its
proofs are about the snapshot: "the status list I read was empty", not "the
tree is clean". This is no stronger than the check a shell script makes. What
it adds is that the act phase must be written against the snapshot's values,
which in the second sketch forced the release tag onto the commit that was
checked instead of wherever `HEAD` had moved to.

A script may also depend on something it cannot check, such as "nothing else
writes to this directory". That is not a proposition, because the state of
the world is not a term. It is declared on a region and listed in the ledger
as a context assumption, without being usable as evidence.

### Validate, then act

The rules above give a script a natural shape. First it parses everything it
needs, which may abort. Then it acquires handles and acts, where nothing can
abort and every failure is a value it must handle. Parsing is not confined to
the first phase: a checker is a total function, so the act phase can apply
one to something it has just read and treat rejection as data. Only lifting a
checker into abort is ruled out there. The parse phase may read the world,
including running commands declared as queries, but holds no handles. The policy "every abort
precedes the first destructive effect" is mostly enforced by that structure,
since acting means holding handles. It guarantees only that the script does
not stop halfway because its own inputs were bad. It says nothing about
whether the actions succeed.

### External commands

A command such as `git` gets a declared interface: which flags exist, the
output type for each combination of flags the declaration covers, and what
each exit code means. Output is parsed against the declared type. The
declaration is an assumed axiom carrying its source and the tool version it
was written for, and it can be promoted to tested by running the command and
comparing.

Each entry also has an effect class. A `query` is declared not to change
anything, which is what allows it in the parse phase. This is one more
unverified claim per entry, and a wrong one breaks the promise that nothing
changes before the act phase.

Exit codes carry less than hoped. Many tools use one code for every failure
and give the reason only in error text, and a declaration that parsed that
text would be a much more fragile assumption. Scripts should expect coarse
failure cases from commands.

A command with no declaration is still usable: its output is bytes and its
exit code a number, and nothing is assumed. Machine-readable output modes are
preferred where a tool has them.

PowerShell and the `usage` specification format already declare
flag-dependent output types, but neither checks the consumer against them or
reports the declaration as an assumption (PA §4). Hand-written command
specifications in current research cover about 60 to 70 commands, and two
earlier attempts at static per-command typing were abandoned (PA §4). This is
the design's largest practical risk.

### Configuration

A configuration is a term of the total fragment, and its schema is a dependent
record type. There are two cases. A configuration written in the language is
type-checked, and its obligations are discharged like any others. One that
arrives as external data, such as JSON, is parsed against the schema, which
constructs the evidence. In both cases the consuming script receives the
evidence with the data and does not recheck.

Existing refinement libraries carry per-field evidence across a decode. The
new part here is evidence that relates fields to each other, as the mechanism
of the language and not a library (PA §5).

### Examples

The notation is in [syntax-sketch.md](syntax-sketch.md). Two scripts are
written out in it, each with what the rules bought and where they pinched:
[rotating backups](sketches/01-rotate-backups.md) and
[a release driven by git](sketches/02-git-release.md). Neither is
machine-checked.

### What is fixed and what is not

Hard to change once built: the seam rule, keeping the ledger outside the
types, separating abort from world failure, and the two exits of a block, because the policy language
and the standard library are defined in terms of all three. Easy to change:
the set of modes, the policy syntax, what a ledger entry records, and which
commands have declarations.

## Alternatives

**Do nothing: use an existing dependently typed language for scripts.** Lean 4
and Idris 2 can run scripts and Lean lists the axioms a definition uses. They
lack graded modes and a declared policy, so goals 2 and 3 are met only in
part or by convention. This is the strongest alternative, and a library or
front-end on one of them may be the right way to build the proposal. A first
step of that kind is in [scripts-in-lean/](../scripts-in-lean/README.md): a
script as data in Lean, with one contract proved.

**Analyse existing shell scripts.** Recent work checks unmodified POSIX shell
against per-command specifications and finds most bugs in its benchmarks
(PA §4). It needs no new language, which matters given how much shell exists.
It cannot let an author state a property of their own and choose how it is
discharged, and it does not report how much of a verdict rests on its
specifications.

**Gradual dependent types.** An unknown type is allowed anywhere and missing
evidence becomes a runtime cast. This meets goal 1 with the least annotation.
A gradual dependent theory cannot keep normalization, graduality and
conservativity together (PA §2), which bears on goal 5. Deferral is chosen by
the checker, not the author, and although one system warns at each deferred
equality, none read keeps an inventory or checks a policy.

**Refinement types with an SMT solver as the foundation.** Light annotations
and much automation. Solver instability is measured, at a few percent of
queries in large projects, and users report the solver as an unpredictable
black box (PA §3). That fails goal 5. The proposal keeps the solver as one
explicit mode.

**A shell with simple types and a linter.** Cheap and available. It cannot
check a consumer against an output type that depends on a flag.

Compared with these, the proposal gives up brevity, the libraries of an
existing language, compatibility with existing scripts, and inferred
imprecision.

## Risks and open questions

- **Command declarations are a large unverified surface.** If most of a ledger
  is assumed declarations, the report says little. Settled by writing
  declarations for a few real commands, promoting them to tested, and seeing
  what remains. Importing specifications that tool authors publish is a
  possible source.
- **Jointly inconsistent axioms.** A ledger can list assumed axioms that
  contradict each other, after which everything checks. The ledger records
  declared non-proofs; it does not detect this. A check that a proof did not
  rest on a contradiction would help; whether it is affordable is open.
- **The cost of a false axiom.** The tagging proposal above is untested.
  Settled by working out which transports the runtime must guard.
- **Explicit transport under axioms.** If common scripts need many manual
  transports, the erased-axiom rule is too costly. Settled by sketching real
  scripts.
- **The handle form is proved without loops.** The claim is that every block
  the surface rules accept expands to a plain program that releases every
  handle, and abandons a handle only when no newer one is open. It is proved
  in Lean for blocks with branches, nested blocks and calls that move handles
  ([handle-form.md](handle-form.md)). Loops are covered only by the
  executable model, which tests several thousand random blocks. That testing
  missed a block the rules should have refused, which was found only when
  the rules were written out for the proof, so the model's verdict on loops
  is weaker than it looked. Handles stored in data, handles captured by
  functions passed as arguments, and one handle depending on another are in
  neither. Settled by adding loops to the proof. The model showed that the
  core needs shared continuations, since a plain tree grows exponentially.
- **Partial failure.** The literature suggests a ladder: stage and publish
  atomically, then idempotent roll-forward, then compensation only where
  neither applies (PA §6). The handle form gives staging for system-backed
  handles and compensation for modelled ones. It gives nothing for
  roll-forward, and compensation does not survive a killed process, as the
  second sketch shows. The form may tempt authors toward compensation where
  an operation that tolerates being repeated would be better. A proposal for
  roll-forward, not yet adopted, is in [rerun-safety.md](rerun-safety.md): a
  region is marked as safe to rerun, and the mark is assumed, tested, or
  derived from what its commands read and write. It would bring part of
  "behaviour when the process is killed" into scope.
- **Interruption.** A signal can arrive while a handle is held. The survey
  suggests holding signals back and delivering them as data at operations
  that can be interrupted. Not designed. The practice survey adds what such a
  rule must decide. The script is usually waiting on a command when the
  signal arrives, so the runtime has to own that wait. Most supervisors
  signal one process, so the runtime must choose whether to pass the signal
  to the command. Abandon actions must finish within the supervisor's grace
  period, which is 10 seconds for Docker, and a second signal must not cut
  them short. A hard kill runs nothing, so a handle whose correctness needs
  its abandon action is weaker than one the kernel releases.
- **The process boundary.** The design says what a command returns and
  nothing about running it. The practice survey lists what is missing, in
  the order its evidence supports. There is no way to retry a step and no
  time limit on a command, and those are the commonest causes of
  intermittent failure in the CI studies. The installed tool is never
  compared with the version a declaration was written for. No rule says
  where a command's standard error goes or what a pipeline's status is. No
  rule says what happens to a running command, and to anything it started,
  when the script stops. There is no lock against two runs at once, no dry
  run, and no trace of commands run. Two smaller omissions: nothing makes it
  an error to ignore a result that carries no handle, and nothing says how a
  record of flags becomes an argument list, so that an operand beginning
  with a dash cannot be read as an option.
- **Command declarations claim more than output formats.** Effect classes and
  modelled handles both rest on the declaration. See the first risk above.
- **Cost of type checking.** Totality does not bound cost. A resource bound on
  normalization may still be needed.
- **Erasure scheme.** Quantities in the manner of Idris 2 would serve both
  erasure and linear handles, but its linearity is described as experimental
  and it lacks quantity polymorphism (PA §3, §6).
- **Is "reviewed" a mode?** Industrial practice distinguishes a justified
  assumption from a bare one (PA §1). It could be a field on assumed entries
  instead.
- **Unknown type or deferred obligations only.** The proposal assumes the
  latter. Revisit if the sketches need too many annotations.
- **Interactive use, pipelines and streaming.** Unaddressed. Regular stream
  types from recent shell research are a starting point (PA §4).
- **Novelty.** Certification standards, which grade assurance by verification
  method, were read only at overview level (PA §8). The statement in the
  summary should be rechecked against them before it is published anywhere.

## Prior art

See [research/prior-art.md](research/prior-art.md) for the literature search, with citations and
a list of what remains unread. Three narrower surveys followed it:
[research/linear-resources-and-early-exit.md](research/linear-resources-and-early-exit.md),
[research/idempotence.md](research/idempotence.md) and
[research/shell-practice.md](research/shell-practice.md), which covers
codified best practice, studies of real script failures, behaviour under
signals and timeouts, and what newer shells changed.

The nearest implemented precedents for the ledger and policy are
SPARK/GNATprove with explicit assumptions, Verus `--no-cheating` with trusted
regions, Agda `--safe` with its infective and coinfective options, Christakis,
Müller and Wüstholz's explicit assumptions (FM 2012), and proof-dependency
tracking for Viper and Gobra (Brugger et al., 2026). Lean users have discussed
a `sorry` carrying a confidence value with a score per declaration; nothing
was built. Tagging an axiom and aggregating over dependencies is therefore a
known idea. What we did not find is a closed set of discharge modes with a
declared, checked policy over the transitive set.

Two results share the name "fire triangle". The one about gradual dependent
types is Lennon-Bertrand et al. (TOPLAS 2022). The one about effects in
dependent type theory, which motivates the seam rule, is Pédrot and Tabareau
(POPL 2020).
