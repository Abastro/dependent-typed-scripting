# Sketch 2: a release driven by git

The second script in the [sketch syntax](../syntax-sketch.md). The first one
was mostly about files. This one is mostly about an external command: nearly
every step runs `git` and depends on what it prints. Nothing here has been
checked by a machine, and library names are made up as needed.

## The task

`release 1.4.0` should check that the checkout is in a fit state, collect the
commit subjects since the previous release as notes, create an annotated tag
`v1.4.0` carrying those notes, and push the tag.

The usual shell version has these faults. It parses output meant for people.
It checks "is the tree clean" and "is this version new" and then acts on
`HEAD`, which may have moved. And when the push fails it leaves a local tag
behind, so the next run fails with "tag already exists".

## The script

```
module Release

policy assumed only Command

command Git = "git"
  version "git 2.47"
  source "written by hand from the manual"

  // Queries: declared not to change the repository.
  query currentBranch : {} -> Query BranchName
  query headCommit    : {} -> Query Hash
  query status        : { format: Porcelain2 } -> Query (List StatusEntry)
  query tags          : { pattern: Glob } -> Query (List Name)
  query log           : { range: Range, fields: List Field } -> Query (List (Row fields))

  // Actions.
  tagCreate : { name: Name, target: Hash, message: Text } -> Command ()
  tagDelete : { name: Name } -> Command ()
  pushTag   : { remote: Name, name: Name } -> Command ()
  exits { 0 = Done, 128 = Fatal }

// One row of `git log` output. Its type is computed from the fields asked
// for, so asking for [Hash, Subject] gives { hash: Hash, subject: Text }.
Row : List Field -> Type = ...

// What the checkout looked like when the script read it. Every proof below
// is about these values, not about the repository.
Snapshot : Type = {
  branch: BranchName,
  commit: Hash,
  status: List StatusEntry,
  released: List Version
}

Release : Type = {
  version: Version,
  snap: Snapshot,
  notes: Text,
  proof onMain: snap.branch == "main",
  proof clean:  snap.status == [],
  proof newer:  All (\v -> v < version) snap.released
}

tagName : Version -> Name = \v -> Name.concat ("v", Version.render v)

parseTag : Name -> Option Version =
  Name.after { prefix = "v" } >> Option.bind Version.parse

// A tag that exists locally and has not been pushed. Only `createTag` can
// make one. Abandoning it deletes the tag.
hide resource LocalTag
  abandon = \tag -> Cmd.run (Git.tagDelete { name = tag.name }) |> Abandon.fromRun

createTag : { name: Name, target: Hash, message: Text }
          -[Act]> Result (RunFailure, LocalTag) = ...

pushTag : { remote: Name, tag: LocalTag }
        -[Act]> Result ((RunFailure, LocalTag), ()) = ...

construct Failure
  CannotTag  : RunFailure -> Failure
  CannotPush : RunFailure -> Failure

main : Args -[Script]> Exit = {Script|
  in args

  rel := {Parse|
    version := Parse.arg { args, name = "version", schema = Version }

    branch := Parse.query (Git.currentBranch {})
    commit := Parse.query (Git.headCommit {})
    status := Parse.query (Git.status { format = Porcelain2 })
    names  := Parse.query (Git.tags { pattern = "v*" })
    snap   := { branch, commit, status, released = names |> List.filterMap parseTag }

    onMain := Parse.check (snap.branch == "main")
    clean  := Parse.check (snap.status == [])
    newer  := Parse.check (All (\v -> v < version) snap.released)

    rows := Parse.query (Git.log {
      range = Range.between {
        after = snap.released |> List.maximum |> Option.map tagName,
        upTo = snap.commit
      },
      fields = [Hash, Subject]
    })
    notes := rows |> List.map (\r -> Text.concat ("- ", r.subject)) |> Text.lines

    out { version, snap, notes, onMain, clean, newer }
  }

  outcome := {Act|
    Ok tag := createTag {
        name = tagName rel.version,
        target = rel.snap.commit,
        message = rel.notes
      }
      else (CannotTag >> fail)

    Ok () := pushTag { remote = "origin", tag }
      else \(err, tag) -> fail (CannotPush err)

    out ()
  }

  out <| outcome |> \case
    Done ()  -> Exit.success
    Failed f -> Exit.failure (describe f)
}
```

The ledger of `main` has one entry, the assumed `Command` declaration of
`Git`. That entry now carries much more than `Tar` did in sketch 1: the output
format of five queries, the claim that those queries change nothing, and the
meaning of exit code 128.

## The act block, expanded

```
r1 <- createTag { ... }
case r1 of
  Err e ->                                  -- holds: nothing
    return (Failed { cause = CannotTag e, abandoned = [] })
  Ok tag ->                                 -- holds: tag
    r2 <- pushTag { remote = "origin", tag }       -- consumes tag
    case r2 of
      Err (e, tag) ->                       -- holds: tag (returned)
        a1 <- LocalTag.abandon tag          -- consumes tag; deletes the local tag
        return (Failed { cause = CannotPush e, abandoned = collect [a1] })
      Ok () ->
        return (Done ())
```

Three paths, and the tag is consumed exactly once on each.

## What the rules bought

**The tag points at the commit that was checked.** Because proofs can only be
about values the script holds, the checks had to be made against a snapshot,
and the snapshot had to include the commit hash. The tag is then created at
`rel.snap.commit`, not at `HEAD`. The shell version tags whatever `HEAD` is by
the time it gets there. The types did not find this race; having to say what
the proofs were about did.

**A failed push leaves no local tag.** `LocalTag` is a handle whose abandon
action deletes the tag. `pushTag` returns it on failure and `fail` abandons
it. This is a compensation, and it needed no new mechanism. The handle form
from sketch 1 already expresses "undo this if a later step fails".

**The log rows are typed by the fields requested.** `Row fields` is computed
from the `fields` argument, so `r.subject` is a type error unless `Subject`
was asked for. This is the first place in either sketch where a type that
depends on a value did work a simple type could not.

**The act phase cannot run without the checks.** `main` cannot build a
`Release` without the three proofs, and the proofs can only come from
`Parse.check` on the snapshot.

## Where the rules pinched

**1. The proofs are about the snapshot, and the type says so, but nothing
connects the snapshot to the repository at act time.** `clean` proves that the
status list the script read was empty. If someone edits a file a second later
it is still a valid proof and no longer a useful one. This is the design
working as intended, and it is also exactly as strong as the shell version's
check. What the script gains is honesty about it and the pinned commit. The
design note says a script may name a fact about its surroundings as an assumed
axiom. This sketch shows that such an axiom has nothing to be a proposition
about, since the repository's state is not a term. A region-level declaration
that shows in the ledger without being a proposition may be the right form.

**2. Queries run in the parse phase, so declarations need an effect class.**
Reading the branch, status and tags must happen before acting, so `Parse` has
to be able to run commands. The declaration marks five entries as `query`,
meaning they do not change the repository. That is one more unverified claim
per entry, and for `git status` it is not quite true: it can refresh the
index unless told not to. A wrong `query` mark breaks the promise that nothing
is changed before the act phase.

**3. Exit codes are too coarse to carry meaning.** `git tag` exits with 128
whether the tag exists, the target is missing or the repository is broken. The
reason is only in the text on standard error. The script therefore has one
`CannotTag` case and cannot tell "already released" from anything else. A
declaration that parsed the error text would be a far more fragile assumption
than one about exit codes.

**4. Compensation is the wrong tool for the commonest failure.** If the
process is killed after `createTag` and before the push, the local tag stays
and the next run fails. Sketch 1's staged file had no such problem because the
operating system reclaims an unnamed file. The literature's ladder puts
idempotent roll-forward above compensation, and this script shows why: an
`ensureTag` that succeeds when the tag already exists at the same commit would
survive a kill, where the handle does not. The handle form encodes
compensation neatly, and that may tempt authors toward it where roll-forward
is better.

Later work ([rerun-safety.md](../rerun-safety.md)) tried this in a model. An
`ensureTag` alone does not make the script safe to rerun: after a kill, the
`newer` check in the parse phase fails on the tag the first run left. The
check has to admit this version at this commit as already done.

**5. A handle that is not backed by the system is a promise, not a fact.**
`LocalTag` is linear in the script, but nothing stops another process from
deleting or moving the tag. Its meaning rests entirely on the `Git`
declaration. Handles from the operating system and handles that only model
the state of another program should probably be told apart.

**6. Release notes are read in the parse phase and could be stale.** The log
is read between the snapshot and the act. It is pinned to the snapshot's
commit, so it cannot drift, but only because the range was built from
`commit` and not from `HEAD`. Nothing forced that. A query type that takes a
snapshot value where a moving name would be accepted is worth considering.

**7. This script has only one compensable step.** A fuller release would bump
a version file, commit, tag and push. That needs two or three pending
resources and an order among their abandon actions, and has not been
sketched.

## What this suggests for the design note

- Say how a script names a fact about its surroundings, given that it is not
  a proposition (pinch 1).
- Add an effect class to command declarations and count it as part of the
  assumption (pinch 2).
- Lower expectations for exit-code meanings and say what a script can do when
  the reason is only in error text (pinch 3).
- State the preference order for partial failure, roll-forward before
  compensation, and note that the handle form covers only the second
  (pinch 4).
- Distinguish system-backed handles from modelled ones (pinch 5).

None of these has been applied to the note yet.
