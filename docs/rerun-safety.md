# Proposal: "safe to rerun" as a checked claim on a region

Status: proposal within the design study. Nothing is implemented. The rule
below has been tried on a toy executable model ([model/rerun.py](../model/rerun.py)),
which is a test and not a proof. Claims about other systems rest on
[research/idempotence.md](research/idempotence.md), cited as "IS" with the
section's subject; that report says which sources were read and which were
not.

Reader: the project author. The decision is whether the design should track
rerun safety at all, and in which of the forms below. It is cheap to reverse,
since no code depends on it. It does add to command declarations, which the
[design note](design-notes.md) already names as its largest risk.

## Summary

A script that is killed half-way leaves work half done. Compensation, which
the handle form expresses, does not help: a killed process runs no cleanup.
What does help is running the script again from the top, and that is correct
only for a script that is safe to rerun. Neither shell practice nor the
current design checks that property, and the second sketch does not have it.

The proposal is that a region can be marked `rerunnable`. The mark is a claim
about the world, recorded in the ledger like a context assumption, and it is
discharged in one of four ways: assumed, tested by killing and rerunning the
region in a fixture, derived from the read and write footprints of the
commands it runs, or derived from a proposition about a plan computed from a
snapshot.

The obvious rule, "every step in the region is idempotent", is not one of the
four. It accepts scripts that are unsafe, and the survey and the model both
show this with two-step examples.

The cost is that each command declaration entry gains a footprint and up to
two marks, all unverified; that the footprint rule turns away the commonest
script shape, "read the state, then act on the difference", so that both
sketches need the plan route in their realistic form; and that the guarantee
holds only while nothing else writes the same resources.

## Problem

The second sketch creates a local tag and then pushes it. If the push fails,
the handle's abandon action deletes the tag. If the process is killed between
the two steps, nothing deletes it, and the next run stops at its own check
that the version is new ([sketch 2](sketches/02-git-release.md), pinch 4).
The design note lists this under partial failure and offers nothing for it.

The usual remedy is roll-forward: make the script safe to run again, and run
it again. The word used for this in practice is "idempotent", which the
sources use for four different properties (IS, four properties):

| Property | Statement |
|---|---|
| State equality | Running a step twice leaves the same state as running it once. |
| No reported change | The tool's second run reports that it changed nothing. |
| Harmless repeat | A repeat causes no damage. |
| Restartable | A run after a partial run completes the work. |

Roll-forward needs the fourth. Debian Policy is the one normative text read
that requires it of scripts, and its text names no check. Configuration
management tools assert the first or second property per module and test it
by comparing the tool's own reports (IS, configuration management). Ansible's
`idempotent` module attribute, added from 2025, is a documentation field with
no check behind it (IS, declared rerun properties).

## Goals

The proposal meets its goals if:

1. A region that is marked and accepted is safe to rerun in the sense defined
   below, under assumptions that are all listed.
2. Every unverified claim behind the verdict appears in the ledger of the
   region, with its mode.
3. No proposition is introduced about the state of the world. The design
   holds that this state is not a term.
4. The common safe idioms are accepted without a proof: overwrite, write to
   a temporary name and rename, ensure, clear and recreate, and create under
   a guard.
5. A rejected region is told which step and which resource are at fault.

Out of scope: that a rerun eventually succeeds; two runs of the same script
at once; writers other than the script; power loss, as distinct from a killed
process; a journal of completed steps; signals.

## Design

### What "safe to rerun" means

A region is **safe to rerun** when, from every starting state in which one
uninterrupted run succeeds, any number of killed runs followed by one
uninterrupted run also succeeds and leaves the same state. A kill may land
between two steps or inside one. "The same state" is judged on the resources
the region's commands declare.

This is the form the formal literature uses for crash and re-execution: a
partial run followed by a complete run must match one complete run. None of
the papers read states it as "f twice equals f once" (IS, formal
definitions).

The claim is relative to one context assumption, that nothing else writes the
region's resources during or between the runs. The design note already has a
ledger entry for such an assumption.

### Why "every step is idempotent" is not the rule

A sequence of steps that are each idempotent can be unsafe to rerun. The
survey lists seven counterexamples, from papers and from local tests (IS,
counterexamples). The shortest in the model, with kills only between steps
and no changing inputs, is:

```
check that `a` does not exist     -- a query, idempotent
write `a`                         -- an overwrite, idempotent
```

Killed after the write, the rerun stops at the check. This is the release
sketch's fault in two lines. Rehearsal's example is as short: copy `src` to
`dst`, then delete `src`; the second run fails because the first removed
`src`.

All of these have one shape. A later step writes something an earlier step
read. The rule therefore has to look at what steps read and write, not at a
mark on each step.

### Footprints on command declarations

Each entry of a command declaration states the resources it reads and the
resources it writes, computed from its arguments. A resource is declared by
the command block and indexed by ordinary total values.

```
command Git = "git"
  resource Ref : Name -> Resource          // a ref in this repository

  query tags : { pattern: Glob } -> Query (List Name)
    reads  Ref (matching pattern)

  tagCreate : { name: Name, target: Hash, message: Text } -> Command ()
    reads  Ref name                        // fails if the tag exists
    writes Ref name

  ensure atomic ensureTag : { name: Name, target: Hash } -> Command TagOutcome
    reads  Ref name
    writes Ref name
```

Two marks join the existing `query`. **`ensure`** claims that the entry
looks at what it writes and that repeating it changes nothing. **`atomic`**
claims that a kill leaves all of its effect or none. A query may also be
marked **`volatile`**, meaning its answer changes between runs without
anyone writing anything, as a clock's does.

From these the checker sorts each step. It does not need a list of classes
written by hand.

| Step | Example | Reads what it writes | Marks |
|---|---|---|---|
| Query | `git rev-parse` | writes nothing | maybe `volatile` |
| Overwrite | `cp -T`, `> file`, `rm -f` | no | |
| Ensure | `mkdir -p`, `ensureTag` | yes | `ensure`, maybe `atomic` |
| Create-only, accumulate, consume | `mkdir`, `git tag`, `>> file`, `mv` | yes | |

An ensure should return three outcomes, as services with idempotency tokens
do: created, already equal, or conflict (IS, idempotency tokens). Shell flags
usually merge the last two. `mkdir -p` accepts a directory with the wrong
mode, and `git tag -f` overwrites.

### The footprint rule

A read is **exposed** when the region has not itself overwritten the resource
first. Its answer then comes from before the region started, and a rerun may
find something else there.

A region is accepted when:

1. No step writes a resource after an exposed read of it.
2. A step that writes a resource it reads, where that read is exposed, is an
   `ensure`.
3. Such an `ensure` is `atomic`.
4. No step reads a `volatile` resource.

One exception builds an ensure out of parts. In "unless `g` exists, do
`body`", the body may write `g` if that write is its last step, the write is
atomic, and nothing the body writes was written earlier in the region.

What this accepts and rejects, as modelled:

| Region | Verdict | Why |
|---|---|---|
| Overwrite `a`; overwrite `b` | accepted | No exposed reads. A torn write is overwritten by the rerun. |
| Write `tmp`; rename `tmp` to `a` | accepted | The rename reads only what the region wrote. |
| Empty `log`; append; append | accepted | The appends follow the region's own overwrite. |
| Remove `a`; create `a` | accepted | The same, for a create-only step. |
| Ensure `a`; copy `a` to `b` | accepted | Rule 2. |
| Unless `a` exists: copy `b` to `tmp`, rename `tmp` to `a` | accepted | The exception. |
| Append to `log` | rejected | Rule 2. A rerun appends twice. |
| Create `a` | rejected | Rule 2. A rerun fails. |
| Ensure `a`; overwrite `a` | rejected | Rule 1. |
| Copy the clock to `a` | rejected | Rule 4. |
| Unless `a` exists: write `a` in place | rejected | The exception needs an atomic write. A kill inside the write leaves half a file, which the guard takes for a finished one. GNU make documents this fault for its own targets (IS, counterexamples). |
| Remove `b`; unless `a` exists: write `b`, create `a` | rejected | A rerun removes `b` and then skips the block that would rewrite it. |

An action that cannot be repeated and has no key, such as sending a message,
is an accumulating step on a resource the script can never overwrite first.
Rule 2 rejects it wherever it stands in the region. Putting it last does not
help, since a kill can land after it and before the script exits. With a key
built from stable values it becomes an ensure on that key.

**Evidence.** In the model, a random search over 150,000 scripts of up to
five steps on four resources, with up to two kills each, found no script that
the rule accepts and that is unsafe. Of those scripts 22,255 were accepted
and ran to completion. That search was run once by hand; the test suite
repeats it on 5,000 scripts. For each of the seven conditions above, the
suite has a script that is unsafe and that the rule accepts once the
condition is dropped. The model has no loops, no branching other than the
guard, and no handles.

### What the footprint rule turns away

The rule is sufficient and far from necessary. It rejects every script that
reads some state and then changes that same state, however carefully.

The release sketch is one. Its parse phase lists the tags and checks that the
requested version is newer than all of them. Its act phase creates a tag. That
is a write after an exposed read. Replacing `tagCreate` with `ensureTag` is
not enough: the check still reads all tags, and after a kill it fails on the
tag the first run left. In the model the sketch as written is rejected and
unsafe, and it is accepted only once the check is dropped.

Two consequences follow. The `rerunnable` mark must cover the queries of the
parse phase, not only the act block. And a script with a real precondition
has to say that its own partial states satisfy it: "no release at or above
this version, except this version at this commit".

The backup sketch is another. It lists the backup directory, publishes
today's archive, and removes what is older than the newest `keep`. Making the
publish repeatable is not enough either, as the next section shows.

### The plan route

For such scripts the region is written in three parts: read a snapshot,
compute a plan from it, apply the plan.

```
plan  : Snapshot -> List Action          // total
apply : Action -> Snapshot -> Snapshot   // total; the declared effect of each action
```

`apply` is a model of what the commands do to the part of the world the
snapshot describes. It is part of the command declarations, and assumed.
Rerun safety is then an ordinary proposition in the total fragment, about two
pure functions:

```
Restartable plan apply =
  (s : Snapshot) -> (done : Prefix (plan s)) ->
    run (plan (run done s)) (run done s) == run (plan s) s
```

Stopping after any prefix of the plan and planning again from the state
reached gives the same result as not stopping. Being a proposition, it is
discharged in the existing modes: proved, solved or tested.

Both sketches show that the proposition does work. In the backup plan, with
publishing made repeatable and nothing else changed, it fails on an empty
directory with `keep = 1`. The first run publishes today's backup and is
killed. The rerun counts today's backup among the old ones and deletes it.
Excluding today's entry from the count fixes the plan. In the release plan,
the check "every existing release is older" refuses the state that the
plan's own first action produces. A check that admits this version at this
commit, with a plan that skips what already exists, passes. Both fixed plans
pass a property test in the model, and both original plans fail it.

The plan route does not look inside an action. Each action must still be
atomic or an overwrite, which the footprint marks state.

### How the claim enters the ledger

`rerunnable` is not a proposition, for the same reason a context assumption
is not. It is a claim about the world attached to a region.

| Discharge | What the ledger of the region gains |
|---|---|
| Assumed | The claim, with a reason. |
| Tested | The claim, with the fixture, the kill points tried and the comparison used. |
| Footprint rule | Nothing for the claim. The footprints and marks of the declarations it used, and the context assumption. |
| Plan route | The proposition, in its mode, if not proved. The `apply` model, and the context assumption. |

A policy stays what it is, a predicate on ledger entries. "The rerun claim of
this module is not assumed" is such a predicate.

The mark goes on the block, with a discharge bracket when the claim is not
derived. The spelling is a placeholder.

```
main : Args -[Script]> Exit = rerunnable {Script| ... }
main : Args -[Script]> Exit = rerunnable [tested| fixture = emptyRepository |] {Script| ... }
```

A tested discharge must compare state, read back through declared queries,
and not the commands' own reports of whether they changed anything. The
practitioner tools compare reports, which an author can silence without
making anything repeatable. The research tools compared captured state, at
much greater cost (IS, testing). A declaration's
`ensure` and `atomic` marks can be promoted from assumed to tested the same
way: run the entry twice, or kill it part-way, in a fixture and compare.

### Where dependent types are used

Footprints are indexed by values, so "these two resources differ" is a
proposition about total terms, for instance that a temporary path is not the
destination. The plan route's obligation is a proposition about total
functions. Both are discharged and reported by the machinery the design
already has. This is the reason to put the feature in this language and not
in a linter.

## Alternatives

| Alternative | Strongest case for it | Why not |
|---|---|---|
| Do nothing | No new declaration burden. Roll-forward stays advice in the library documentation. | The fault in sketch 2 stays invisible to the checker, and the handle form keeps steering authors toward compensation, which a kill defeats. |
| A mark per command and nothing else | The simplest thing, and what Ansible's attribute does. A region is accepted when every step is marked idempotent. | Unsound. The model finds an unsafe accepted script of two steps. |
| Testing only | No footprints at all. Kill the region after each step in a fixture and rerun. | Kept, as the tested discharge. As the only route it gives point samples, needs a fixture for every script, and tells the author nothing about why a region fails. |
| A journal of completed steps | General: any step may appear, and durable-execution systems get exactly-once this way. | A kill between a command's effect and the journal write leaves the step done and unrecorded, so steps must be restartable anyway (IS, journal). It adds a durable file with its own crash behaviour. It could be added later to pin the answers of volatile queries. |
| Pre, post and crash conditions per command | The most general, and the only one that reasons inside a step (Argosy, FSCQ). | Needs the state of the world as a term, which the design rules out. The plan route is this idea restricted to a declared model. |

The recommendation gives up generality. A script that fits neither route can
only assume or test its claim.

## Risks and open questions

- **The rule is unproved.** It is checked on a toy world. Settled by a proof
  over a small script calculus, which also needs loops and branching on query
  results.
- **What a resource is.** Paths alias through symbolic links, and removing a
  directory writes everything under it. The rule needs to know when two
  resources may be the same and when they must be. Settled by writing
  footprints for the commands of both sketches, including one deliberately
  aliased path.
- **The declaration burden.** Every entry gains a footprint, and a wrong one
  voids the verdict silently. The survey's open question is whether testing
  should be the default route for that reason (IS, open questions). Settled
  by the same exercise, counting declarations against regions accepted.
- **Few real commands are atomic.** `rename` and `git update-ref` are; `cp`
  and most others are not. The rule may accept little beyond scripts written
  with the library's own publish and ensure operations.
- **Rule 4 is too strict.** A script may read the clock to write a log line.
  The research handles this by tracking which values reach which writes (IS,
  sufficient conditions). Not designed.
- **Failed runs and compensation.** The definition covers killed runs. A run
  that ends through `fail` also leaves a partial state, after its abandon
  actions. An abandon action that deletes only what its own run created
  looks harmless to a later rerun, and one that deletes what an ensure found
  already present is a fault with or without reruns. Neither is modelled.
- **Stuck and damaged are one verdict.** A rerun that refuses to proceed and a
  rerun that deletes a backup are both "unsafe" here. The survey suggests
  reporting them apart.
- **Novelty.** Within what the survey read, no system grades an idempotence
  claim by how it was established or checks a region against declared
  footprints of commands (IS, what nothing read does). The list of unread
  work is long and includes recent preprints.

## If adopted

The design note would gain a section on rerun safety, a footprint and marks
in the section on external commands, and a narrower "out of scope" line: the
state left by a killed process stays unspecified, and what a rerun does from
that state comes into scope. Sketch 2 would be rewritten with `ensureTag` and
a precondition that admits its own partial states. Sketch 1 would be
rewritten around a plan.
