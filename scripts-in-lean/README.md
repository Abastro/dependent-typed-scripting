# Scripts in Lean

Scripts written as data inside Lean 4, so that a contract for a script can
be proved today, before the language of the
[design note](../docs/design-notes.md) exists. The design note lists "a
library on an existing dependently typed language" as its strongest
alternative. This is the smallest form of it.

Status: one script, the dump stage of a nightly backup, with two
guarantees proved. It compiles to a program, `dump-stage`, that runs the
proved script with real processes. That program has been run against
stand-in programs only, not against a real database or backup store.

## Run the checks

Requires [elan](https://github.com/leanprover/elan). The toolchain is
pinned in `lean-toolchain`.

```
cd scripts-in-lean
./check.sh
```

Expected result: the build succeeds, three lines say `refused as planted`,
six say `as expected`, and the last line is `all checks passed`. The `scripts-in-lean` workflow
runs the same script on every pull request that touches this directory.

## How a script is written

A script is a tree ([Script.lean](ScriptsInLean/Script.lean)). Each node
performs one command, and what follows is a function of the reply. The two
options of the design note map onto it directly.

| Option in the design | Here |
|---|---|
| Handle: a failed operation is a value, and every outcome gets a case | The reply is an inductive type and the script matches on it. Lean refuses a match that leaves out a case. |
| Assume: a named entry in a ledger | A hypothesis in the statement of the script's theorem. The statement is the ledger. |
| No third option | `check.sh` refuses any proof that uses `sorry` or an added axiom. |

The tree is read in two ways. `Script.run` answers each command from a
model of the world, and proofs are about this reading. `Script.execute`
performs each command through a handler, and is the reading that would
run.

## What is proved

The script is `nightly` in
[DumpThenPublish.lean](ScriptsInLean/DumpThenPublish.lean): for each
database, dump it to a staging file and rename that file over the
published dump, then take a snapshot. A failure ends the run with a
report.

| Theorem | Guarantee | Holds |
|---|---|---|
| `nightly_ends_as_it_says` | The ending of a run is true of the run. "Snapshot taken" means every database was dumped and published and the snapshot succeeded. A failed ending means the report was sent, and says whether it arrived. | In every world. |
| `nightly_keeps_published_dumps_whole` | After every step of a run, each published dump is the file that was there before the run or a whole dump. Because it holds after every step, it holds for a run that is stopped part-way. | Where the commands behave as listed below, and no staging file is also a published file. |

### What the second guarantee relies on

These are the fields of `ToolsBehave`. Each is a statement about a
program this project does not write.

| Hypothesis | About |
|---|---|
| `dump_succeeded_is_whole` | A dump that reports success has written a whole dump. |
| `dump_writes_its_file_only` | A dump changes no file but the one it writes to. |
| `rename_succeeded_moves` | A rename that reports success has put the source in the target's place. |
| `rename_failed_keeps_target` | A rename that reports failure has left the target as it was. |
| `rename_touches_its_files_only` | A rename changes no file but its source and target. |
| `snapshot_keeps_files`, `report_keeps_files` | The snapshot and the report change no file. |

Three more things are relied on and are not hypotheses, because the model
cannot express them. They have to be carried in the account of whatever
system uses the script.

- Nothing else changes the published or staging files during a run. In
  the model the world changes only when the script performs a command.
- Every command returns. A command that hangs is not modelled.
- The handler given to `Script.execute` performs the commands that the
  hypotheses describe, and compiled Lean follows the tree.

## Run the script

```
lake build dump-stage
.lake/build/bin/dump-stage <dump program> <snapshot program> <report program> \
  <name:staging:published>...
```

The dump program is started once per database with the name as its
argument, and its output goes to the staging file. The report program
gets the failure as its argument. The exit status is 0 for a snapshot, 1
for a failure that was reported, 2 for a failure whose report did not
arrive, and 64 for arguments that are refused.

## How a broken script or a hollow proof is caught

Each kind of fault has a fixture, and the build fails if a fixture stops
doing its job.

| Fault | Fixture | What shows it is caught |
|---|---|---|
| A dump is published before it is known to be whole | [Faults/PublishWithoutLooking.lean](ScriptsInLean/Faults/PublishWithoutLooking.lean) | A theorem: the contract is false for the changed script. The proof gives a world where the commands behave and a partial dump is published. |
| A failure ends as "reported" with no report sent | [Faults/SilentFallback.lean](ScriptsInLean/Faults/SilentFallback.lean) | A theorem: the contract is false for the changed script. |
| A proof is replaced by `sorry` | [must-fail/ProofReplacedBySorry.lean](must-fail/ProofReplacedBySorry.lean) | `check.sh` requires that the file is refused and that the error names the theorem and `sorryAx`. |
| An assumption is added as an axiom | [must-fail/AssumptionAddedAsAxiom.lean](must-fail/AssumptionAddedAsAxiom.lean) | The same, naming the axiom. |
| The axiom check looks at nothing | [must-fail/NothingToCheck.lean](must-fail/NothingToCheck.lean) | The same. |

The first two are stronger than a failing test. A test shows that one
wrong script fails on one input. These theorems show that the contract
excludes the wrong script, so the contract was not written loosely enough
to accept it.

## What is not covered

- **A contract that is weakened.** Someone can edit `EndingIsTrue` or
  `ToolsBehave` until a broken script fits. Nothing here compares a
  contract with what the system's account says the script guarantees.
- **The handler.** [RunDumpStage.lean](ScriptsInLean/RunDumpStage.lean)
  starts the real processes, and no theorem says that it does what
  `ToolsBehave` assumes of each command. `test-dump-stage.sh` tests it on
  six cases with stand-in programs. The check that no staging file is
  also a published file is written twice, once as the proposition the
  theorem needs and once as the test the program runs, and the two are
  not proved to agree.
- **Loops without a bound, time limits, signals.** A script here is a
  finite tree. A loop over a list is written as a fold, as `nightly` does.
- **Handles and the two exits of a block.** [handle-form.md](../docs/handle-form.md)
  proves that form on its own. It is not joined with this one.
