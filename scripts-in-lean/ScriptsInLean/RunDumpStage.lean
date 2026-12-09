import ScriptsInLean.DumpThenPublish

/-!
# Running the dump stage with real processes

A handler for the commands of `DumpThenPublish`, and a program that
executes the proved script `nightly` through it. The script is the same
value the theorems are about. What is not proved is this file: that each
case of `performCommand` does what `ToolsBehave` says of its command.
`check.sh` tests it against stand-in programs.

The programs to run are given by the caller, so nothing here names a
database engine or a backup tool.

| Command | What is run |
|---|---|
| `dumpDatabase name into` | `<dump program> name`, with its output written to `into` |
| `rename source target` | the system's rename |
| `takeSnapshot` | `<snapshot program>` |
| `reportFailure failure` | `<report program> <text of the failure>` |
-/

namespace ScriptsInLean.DumpThenPublish

/-- The programs the handler starts. -/
structure Programs where
  dump : String
  snapshot : String
  report : String

def Failure.describe : Failure → String
  | .dumpFailed database => s!"dump failed: {database}"
  | .publishFailed database => s!"publish failed: {database}"
  | .snapshotFailed => "snapshot failed"

/-- Copy everything a process writes into a file. -/
partial def copyOutput (source target : IO.FS.Handle) : IO Unit := do
  let chunk ← source.read 65536
  if chunk.isEmpty then
    return
  target.write chunk
  copyOutput source target

/-- Run a program and say whether it exited with status zero. A program
that cannot be started counts as failed. -/
def runProgram (program : String) (arguments : Array String) : IO Outcome := do
  try
    let child ← IO.Process.spawn { cmd := program, args := arguments }
    return if (← child.wait) == 0 then .succeeded else .failed
  catch _ =>
    return .failed

/-- Run the dump program with its output going to a file. It succeeds only
if the program exited with status zero and every write to the file did. -/
def dumpInto (program database : String) (into : Path) : IO Outcome := do
  try
    let target ← IO.FS.Handle.mk into .write
    let child ← IO.Process.spawn
      { cmd := program, args := #[database], stdout := .piped }
    copyOutput child.stdout target
    target.flush
    return if (← child.wait) == 0 then .succeeded else .failed
  catch _ =>
    return .failed

def performCommand (programs : Programs) : (command : Command) → IO (Reply command)
  | .dumpDatabase database into => dumpInto programs.dump database into
  | .rename source target => do
    try
      IO.FS.rename source target
      return .succeeded
    catch _ =>
      return .failed
  | .takeSnapshot => runProgram programs.snapshot #[]
  | .reportFailure failure => runProgram programs.report #[failure.describe]

def Ending.describe : Ending → String
  | .snapshotTaken => "snapshot taken"
  | .failedAndReported failure => s!"failed and reported: {failure.describe}"
  | .failedAndReportLost failure => s!"failed, and the report did not arrive: {failure.describe}"

/-- Exit status of the program: zero only for a snapshot. -/
def Ending.exitStatus : Ending → UInt32
  | .snapshotTaken => 0
  | .failedAndReported _ => 1
  | .failedAndReportLost _ => 2

/-- `name:staging:published` -/
def parseDatabase (text : String) : Option Database :=
  match text.splitOn ":" with
  | [name, staging, published] => some { name, staging, published }
  | _ => none

/-- No staging file is also a published file, decided for a given list.
It is the condition of `nightly_keeps_published_dumps_whole`, so a list
that breaks it is refused before anything runs. -/
def stagingApart (databases : List Database) : Bool :=
  databases.all fun staged => databases.all fun published =>
    staged.staging != published.published

def usage : String :=
  "usage: dump-stage <dump program> <snapshot program> <report program> " ++
  "<name:staging:published>..."

def main (arguments : List String) : IO UInt32 := do
  match arguments with
  | dump :: snapshot :: report :: databaseTexts =>
    let some databases := databaseTexts.mapM parseDatabase
      | do IO.eprintln usage; return 64
    unless stagingApart databases do
      IO.eprintln "refused: a staging file is also a published file"
      return 64
    let ending ← (nightly databases).execute (performCommand { dump, snapshot, report })
    IO.println ending.describe
    return ending.exitStatus
  | _ => do IO.eprintln usage; return 64

end ScriptsInLean.DumpThenPublish
