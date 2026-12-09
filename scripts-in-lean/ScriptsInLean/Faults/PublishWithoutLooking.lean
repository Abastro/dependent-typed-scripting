import ScriptsInLean.DumpThenPublish

/-!
# Planted fault `broken-guarantee`: a dump published before it is known to be whole

The script below differs from `dumpThenPublish` in one place: it renames
the staging file into place whatever the dump command answered. The theorem
shows that the contract `KeepsPublishedDumpsWhole` is false for it, by
giving a world in which the commands behave and a partial dump is
published.

This is the failing fixture of that contract. It shows that the contract
can fail, and for exactly the change it is meant to catch.
-/

namespace ScriptsInLean.DumpThenPublish.Faults

/-- The fault: the reply of the dump command is not looked at. -/
def publishWithoutLooking (database : Database) (next : BackupScript) : BackupScript :=
  .perform (.dumpDatabase database.name database.staging) fun _ =>
    .perform (.rename database.staging database.published) fun
      | .failed => reportAndEnd (.publishFailed database.name)
      | .succeeded => next

def nightlyWithoutLooking (databases : List Database) : BackupScript :=
  databases.foldr publishWithoutLooking snapshot

def oneDatabase : Database :=
  { name := "main", staging := "dump.sql.tmp", published := "dump.sql" }

/-- A world is the content of every file. A content is `true` for a whole
dump and `false` for a partial one. -/
abbrev Files := Path → Option Bool

/-- Commands that behave as `ToolsBehave` asks, on a night when the dump
fails and leaves a partial file behind. -/
def nightTheDumpFails : Tools Command Reply Files where
  respond
    | .dumpDatabase _ into, files =>
      (.failed, fun path => if path = into then some false else files path)
    | .rename source target, files =>
      (.succeeded, fun path =>
        if path = target then files source
        else if path = source then none
        else files path)
    | .takeSnapshot, files => (.succeeded, files)
    | .reportFailure _, files => (.succeeded, files)

theorem nightTheDumpFails_behaves :
    ToolsBehave nightTheDumpFails (fun files path => files path) (fun whole => whole = true) where
  dump_succeeded_is_whole := by intro _ _ _ succeeded; cases succeeded
  dump_writes_its_file_only := by
    intro _ _ _ path elsewhere
    simp [nightTheDumpFails, elsewhere]
  rename_succeeded_moves := by intros; simp [nightTheDumpFails]
  rename_failed_keeps_target := by intro _ _ _ failed; cases failed
  rename_touches_its_files_only := by
    intro _ _ _ path notSource notTarget
    simp [nightTheDumpFails, notSource, notTarget]
  snapshot_keeps_files := by intros; rfl
  report_keeps_files := by intros; rfl

/-- On that night the faulty script publishes the partial dump: after its
second step, the rename, the published file is not whole. -/
theorem partial_dump_is_published :
    ∃ step ∈ ((nightlyWithoutLooking [oneDatabase]).run nightTheDumpFails
        (fun _ => some true)).2,
      step.after oneDatabase.published = some false :=
  ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by
    simp [oneDatabase, nightTheDumpFails]⟩

/-- The contract catches the fault. -/
theorem publishWithoutLooking_breaks_the_guarantee :
    ¬ KeepsPublishedDumpsWhole [oneDatabase] (nightlyWithoutLooking [oneDatabase]) := by
  intro keeps
  obtain ⟨step, taken, publishedPartial⟩ := partial_dump_is_published
  have acceptable := keeps Files Bool nightTheDumpFails (fun files path => files path)
    (fun whole => whole = true) nightTheDumpFails_behaves (fun _ => some true)
    step taken oneDatabase List.mem_cons_self
  simp [Acceptable, publishedPartial] at acceptable

end ScriptsInLean.DumpThenPublish.Faults
