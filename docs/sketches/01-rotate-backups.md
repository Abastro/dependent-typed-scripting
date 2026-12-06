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

main : Args -[Script]> Exit = {Script|
  in args

  req := {Parse|
    source    := Parse.arg { args, name = "source", schema = Path }
    backupDir := Parse.arg { args, name = "dir", schema = Path }
    keep      := Parse.arg { args, name = "keep", schema = Nat }
    keepPos   := Parse.check (keep >= 1)
    out { source, backupDir, keep, keepPos }
  }

  {Act|
    today := Clock.today

    Ok dir := Dir.open req.backupDir
      else \err -> out (Exit.failure (describe err))

    (dir, listed) := Dir.list dir
    Ok names := listed
      else \err -> {Act| Dir.close dir; out (Exit.failure (describe err)) }

    old := doomed {
      existing = names |> List.filterMap parseName,
      keep = req.keep,
      keepPos = req.keepPos
    }

    // An unnamed file in the backup directory. It has no name until it is
    // published, so a failed archive never looks like a backup.
    (dir, opened) := Dir.stage dir
    Ok staged := opened
      else \err -> {Act| Dir.close dir; out (Exit.failure (describe err)) }

    (staged, filled) := Stage.fill (staged,
      Tar.create { source = req.source, compress = Gzip, to = Stdout })
    Ok Done := filled
      else \err -> {Act|
        Stage.discard staged
        Dir.close dir
        out (Exit.failure (describe err))
      }

    (dir, published) := Stage.publish {
      dir, staged,
      name = nameFor today,
      mode = CreateOnly,
      level = Durable
    }
    Ok () := published
      else \(err, staged) -> {Act|
        Stage.discard staged
        Dir.close dir
        out (Exit.failure (describe err))
      }

    (dir, failures) := Dir.removeEach (dir, old |> List.map (.text))
    Dir.close dir

    out <| failures |> \case
      [] -> Exit.success
      fs -> Exit.failure (describeAll fs)
  }
}
```

The ledger of `main` has one entry: the assumed `Command` declaration of
`Tar`. The policy accepts it.

## What the rules bought

**The three shell faults are type errors or cannot be written.**

- A failed `tar` cannot leave a named archive. The staged file is linear, so
  each branch must either publish or discard it, and publishing is a separate
  operation that only runs after `filled` matched `Ok Done`.
- `keep = 0` aborts in the `Parse` block, before anything is opened.
  `Nat.pred` cannot be called without the evidence, so the subtraction that
  makes room for the new archive cannot underflow.
- Only names that render back from a date are treated as backups. `doomed`
  takes `List BackupName`, so a stray file cannot be passed to it.

**Tar's exit code 1 had to be faced.** The declaration says exit 1 means files
changed while being read. `Ok Done := filled` does not match it, so the script
as written refuses to publish such an archive. A shell script that checks
`$? -ne 0` makes the same choice without knowing it, and one that does not
check makes the opposite choice. Either is defensible; here it is visible.

**The new archive is safe by construction, not by proof.** An earlier draft
computed the deletion list after publishing and needed evidence that the new
name was not in it, which fails if an existing backup carries a later date
than today. Computing `doomed` from the listing alone removes the obligation.
The types did not find this; writing the obligation down did.

## Where the rules pinched

**1. Cleanup is repeated in every failure branch.** Four `else` branches each
close `dir`, and two also discard `staged`. This is linearity doing its job,
and it is also the noisiest part of the script. A scoped form would remove
it: an operation that takes the body as a function, hands it the handle, and
releases the handle when the body returns. The body would then leave early
with a failure value and no manual cleanup. This needs a decision on how
early exit from a scope works when abort is not allowed.

**2. Handles are threaded by hand.** `(dir, listed) := Dir.list dir` returns
the handle next to the result on every call. Rebinding keeps the names
stable, but the pairing is clutter. The scoped form above could also thread
the handle implicitly.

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

- Add a scoped-handle form and decide how leaving it early works (pinch 1, 2).
- Say that sums of linear values are the default for operation results and
  that computed result types are the exception (pinch 3).
- Rewrite the open question about the phase structure in light of pinch 4.
- State exactly which world reads are allowed in `Parse` (pinch 7).

None of these has been applied to the note yet.
