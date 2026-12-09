# Sketch 1: rotating backups

A script written in the [sketch syntax](../syntax-sketch.md) to see where the
rules in the [design note](../design-notes.md) help and where they pinch.
Nothing here has been checked by a machine. Library names are made up as
needed, and each one is a claim that such an operation can be given that type.

## The task

Archive a source directory into a backup directory as
`backup-YYYY-MM-DD.tar.gz`, then delete the oldest backups so that at most
`keep` remain. In shell this is a dozen lines, and the usual versions have
these faults: a failed `tar` leaves a truncated archive that counts as a
backup, `keep=0` deletes everything including the new archive, and files in
the directory that are not backups get sorted in with the rest.

## The script

```
module RotateBackups

policy assumed only Command

command Tar = "tar"
  version "GNU tar 1.35"
  source "written by hand from the manual"

  create : { source: Path, compress: Compress, to: Stdout } -> Command Bytes
  exits { 0 = Done, 1 = FilesChanged, 2 = Fatal }

Request : Type = {
  source: Path,
  backupDir: Path,
  keep: Nat,
  proof keepPos: keep >= 1
}

// A file name together with the date it encodes. The proof says the name is
// exactly what that date renders to, so nothing else in the directory can
// pass for a backup.
BackupName : Type = {
  text: Name,
  date: Date,
  proof shape: text == nameFor date
}

nameFor : Date -> Name =
  \date -> Name.concat ("backup-", Date.renderIso date, ".tar.gz")

// Total. Returns the evidence when the name has the right shape.
parseName : Name -> Option BackupName =
  \text ->
    text
      |> Name.between { prefix = "backup-", suffix = ".tar.gz" }
      |> Option.bind Date.parseIso
      |> Option.bind (\date ->
           Name.sameAs (text, nameFor date)
             |> Option.map (\shape -> { text, date, shape }))

// The backups to delete: all but the newest (keep - 1), leaving room for
// the one about to be made. Total, and never mentions the new archive.
doomed : { existing: List BackupName, keep: Nat, proof keepPos: keep >= 1 }
      -> List BackupName =
  \case { existing, keep, keepPos } ->
    existing
      |> List.sortDescBy (.date)
      |> List.drop (Nat.pred { n = keep, pos = keepPos })

construct Failure
  CannotOpen    : OpenError -> Failure
  CannotList    : ListError -> Failure
  CannotStage   : StageError -> Failure
  ArchiveFailed : Result (FillError, TarExit) -> Failure
  CannotPublish : PublishError -> Failure
  CannotClose   : CloseError -> Failure

main : Args -[Script]> Exit = {Script|
  in args

  req := {Parse|
    source    := Parse.arg { args, name = "source", schema = Path }
    backupDir := Parse.arg { args, name = "dir", schema = Path }
    keep      := Parse.arg { args, name = "keep", schema = Nat }
    keepPos   := Parse.check (keep >= 1)
    out { source, backupDir, keep, keepPos }
  }

  outcome := {Act|
    today := Clock.today

    Ok dir   := Dir.open req.backupDir  else (CannotOpen >> fail)
    Ok names := Dir.list dir            else (CannotList >> fail)

    old := doomed {
      existing = names |> List.filterMap parseName,
      keep = req.keep,
      keepPos = req.keepPos
    }

    // An unnamed file in the backup directory. It has no name until it is
    // published, so a failed archive never looks like a backup.
    Ok staged := Dir.stage dir          else (CannotStage >> fail)

    Ok Done := Stage.fill (staged,
        Tar.create { source = req.source, compress = Gzip, to = Stdout })
      else (ArchiveFailed >> fail)

    Ok () := Stage.publish {
        dir, staged,
        name = nameFor today,
        mode = CreateOnly,
        level = Durable
      }
      else \(err, staged) -> fail (CannotPublish err)

    failures := Dir.removeEach (dir, old |> List.map (.text))
    Ok () := Dir.close dir              else (CannotClose >> fail)
    out failures
  }

  out <| outcome |> \case
    Done []       -> Exit.success
    Done failures -> Exit.failure (describeAll failures)
    Failed f      -> Exit.failure (describe f)
}
```

The ledger of `main` has one entry: the assumed `Command` declaration of
`Tar`. The policy accepts it.

## What the rules bought

**The three shell faults are type errors or cannot be written.**

- A failed `tar` cannot leave a named archive. The staged file is linear, so
  it is either published or abandoned by `fail`, and publishing is a separate
  operation that only runs after the fill matched `Ok Done`.
- `keep = 0` aborts in the `Parse` block, before anything is opened.
  `Nat.pred` cannot be called without the evidence, so the subtraction that
  makes room for the new archive cannot underflow.
- Only names that render back from a date are treated as backups. `doomed`
  takes `List BackupName`, so a stray file cannot be passed to it.

**Tar's exit code 1 had to be faced.** The declaration says exit 1 means files
changed while being read. The pattern `Ok Done` does not match it, so the script
as written refuses to publish such an archive. A shell script that checks
`$? -ne 0` makes the same choice without knowing it, and one that does not
check makes the opposite choice. Either is defensible; here it is visible.

**The new archive is safe by construction, not by proof.** An earlier draft
computed the deletion list after publishing and needed evidence that the new
name was not in it, which fails if an existing backup carries a later date
than today. Computing `doomed` from the listing alone removes the obligation.
The types did not find this; writing the obligation down did.

## Where the rules pinched

**1. Cleanup was repeated in every failure branch.** The first version of
this script closed `dir` in four `else` branches and discarded `staged` in
two. The `fail` exit now does this: it abandons whatever the block still
holds. The version above is the result. See
[the expansion](01-rotate-backups-expansion.md) for what `fail` stands for at
each exit.

**2. Handles were threaded by hand.** The first version wrote
`(dir, listed) := Dir.list dir` on every call. Operations now borrow the
handle. The expansion shows the threading that the borrow stands for.

**3. Outcome-dependent types were not needed.** Every operation here returns
a sum whose branches carry the handles that still exist: `publish` returns
the staged file inside its error. A type computed from the outcome, as in
Idris's resource protocols, is only needed when a handle stays held and
changes state in place. The design note cites the stronger mechanism; plain
sums of linear values may be enough for the standard library.

**4. Parsing after acting was not a problem.** The directory listing is read
in the `Act` block and its names must be parsed there. That works because
`parseName` is a total function returning `Option`, and `Parse` is only what
you get by lifting such a checker into abort. The note's worry that the
two-phase shape is too rigid is weaker than stated: inside `Act`, rejection
is handled as data like any other failure.

**5. The command writes to standard output so it can be staged.** `tar` takes
a path and has ambient authority, so the script cannot hand it the staged
file. It works here because `tar` can write to standard output. A command
that insists on creating its own output file would have to write into a
private directory, and the claim that nothing else touches that directory
would be an assumed entry.

**6. `Dir.removeEach` hides a loop.** It returns the failures as a list, which
is the right shape, but a hand-written loop over a list while holding `dir`
has not been sketched and may show more threading.

**7. Which world reads `Parse` allows is not pinned down.** The syntax sketch
says `Parse` may read the world but not hold handles, which covers reading a
configuration file whole. `Clock.today` is in `Act` here only because nothing
before it needed the date. Reading a file whole still opens and closes a
handle inside the library, so the rule needs an exact statement.

## What this suggests for the design note

- Add the handle form with its two exits, which came out of pinches 1 and 2
  and is now in the syntax sketch.
- Say that sums of linear values are the default for operation results and
  that computed result types are the exception (pinch 3).
- Rewrite the open question about the phase structure in light of pinch 4.
- State exactly which world reads are allowed in `Parse` (pinch 7).

None of these has been applied to the note yet.

## Rerunning this script

Later work ([rerun-safety.md](../rerun-safety.md)) asked what happens when
this script is killed and started again.

As written it is harmless and stuck. Killed after the publish and before the
removals, the rerun fails at `Stage.publish`, because `CreateOnly` refuses
the name that already exists. Nothing is lost, and the old backups are never
removed until the next day.

The obvious repair, publishing with a mode that replaces, is worse. The rerun
lists the directory, counts today's backup among the existing ones, and so
dooms one backup more than it should. With `keep = 1` it dooms today's own
backup, publishes it again, and then removes it. The model reproduces this.
The repair that works is to leave today's name out of the list given to
`doomed`.

The script also reads the clock, so a rerun after midnight is a different
script run. The proposal's footprint rule rejects that outright, and its
plan route would take `today` as an input.
