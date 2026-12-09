import ScriptsInLean.Script

/-!
# Dump each database, publish the dump, take a snapshot

The first script with a proved contract. It is the dump stage of a nightly
backup: each database is dumped to a staging file, the staging file is
renamed over the published dump, and then a snapshot is taken. Any failure
ends the run with a report.

Two guarantees are proved.

* `nightly_ends_as_it_says`: the ending of a run says what happened in it.
  A run that ends `snapshotTaken` dumped and published every database and
  took the snapshot. A run that ends as failed sent a report, and the ending
  says whether the report arrived. This holds for every world.
* `nightly_keeps_published_dumps_whole`: at every step of a run, each
  published dump is either the file that was there before the run or a
  whole dump. This holds where the commands behave as `ToolsBehave` says,
  and those hypotheses are what the script relies on.

The second guarantee is stated for every step and not for the end only, so
it also covers a run that is stopped part-way.
-/

namespace ScriptsInLean.DumpThenPublish

abbrev Path := String

/-- A database to dump: its name, the file the dump is written to, and the
file the finished dump is published as. -/
structure Database where
  name : String
  staging : Path
  published : Path

/-- Why a run failed. -/
inductive Failure where
  | dumpFailed (database : String)
  | publishFailed (database : String)
  | snapshotFailed
  deriving DecidableEq, Repr

inductive Command where
  /-- Dump the named database into a file. -/
  | dumpDatabase (database : String) (into : Path)
  /-- Rename a file over another. -/
  | rename (source target : Path)
  /-- Take the snapshot of everything, the published dumps included. -/
  | takeSnapshot
  /-- Tell the owner that the run failed. -/
  | reportFailure (failure : Failure)
  deriving DecidableEq, Repr

/-- What a command answers: only whether it succeeded. -/
inductive Outcome where
  | succeeded
  | failed
  deriving DecidableEq, Repr

abbrev Reply : Command → Type := fun _ => Outcome

/-- How a run ends. The three cases are separate constructors, so a failed
run cannot be passed off as a normal one without changing this type or
breaking `nightly_ends_as_it_says`. -/
inductive Ending where
  | snapshotTaken
  | failedAndReported (failure : Failure)
  | failedAndReportLost (failure : Failure)
  deriving DecidableEq, Repr

abbrev BackupScript := Script Command Reply Ending

/-- Send the report and end as failed. A report that does not arrive is its
own ending. -/
def reportAndEnd (failure : Failure) : BackupScript :=
  .perform (.reportFailure failure) fun
    | .succeeded => .finish (.failedAndReported failure)
    | .failed => .finish (.failedAndReportLost failure)

/-- Dump one database and publish the dump, then go on with `next`. The
rename happens only after the dump command said it succeeded. -/
def dumpThenPublish (database : Database) (next : BackupScript) : BackupScript :=
  .perform (.dumpDatabase database.name database.staging) fun
    | .failed => reportAndEnd (.dumpFailed database.name)
    | .succeeded =>
      .perform (.rename database.staging database.published) fun
        | .failed => reportAndEnd (.publishFailed database.name)
        | .succeeded => next

def snapshot : BackupScript :=
  .perform .takeSnapshot fun
    | .succeeded => .finish .snapshotTaken
    | .failed => reportAndEnd .snapshotFailed

/-- The script: every database in turn, then the snapshot. -/
def nightly (databases : List Database) : BackupScript :=
  databases.foldr dumpThenPublish snapshot

/-! ## First guarantee: the ending says what happened -/

/-- What each ending claims about the steps of its run. -/
def EndingIsTrue {World : Type} (databases : List Database) :
    Ending × List (Step Command Reply World) → Prop
  | (.snapshotTaken, steps) =>
    (∀ database ∈ databases,
      Performed steps (.dumpDatabase database.name database.staging) .succeeded ∧
      Performed steps (.rename database.staging database.published) .succeeded) ∧
    Performed steps .takeSnapshot .succeeded
  | (.failedAndReported failure, steps) =>
    Performed steps (.reportFailure failure) .succeeded
  | (.failedAndReportLost failure, steps) =>
    Performed steps (.reportFailure failure) .failed

/-- The contract, as a property of any script for these databases: in every
world, from every starting point, the ending is true of the run. -/
def EndsAsItSays (databases : List Database) (script : BackupScript) : Prop :=
  ∀ (World : Type) (tools : Tools Command Reply World) (before : World),
    EndingIsTrue databases (script.run tools before)

theorem EndingIsTrue.later {World : Type} {databases : List Database} {ending : Ending}
    {steps : List (Step Command Reply World)} (step : Step Command Reply World)
    (isTrue : EndingIsTrue databases (ending, steps)) :
    EndingIsTrue databases (ending, step :: steps) := by
  cases ending with
  | snapshotTaken =>
    exact ⟨fun database listed =>
      ⟨(isTrue.1 database listed).1.later step, (isTrue.1 database listed).2.later step⟩,
      isTrue.2.later step⟩
  | failedAndReported failure => exact Performed.later step isTrue
  | failedAndReportLost failure => exact Performed.later step isTrue

theorem reportAndEnd_ends_as_it_says {World : Type} (databases : List Database)
    (failure : Failure) (tools : Tools Command Reply World) (before : World) :
    EndingIsTrue databases ((reportAndEnd failure).run tools before) := by
  simp only [reportAndEnd, Script.run]
  cases (tools.respond (.reportFailure failure) before).1 <;>
    exact Performed.first _ _ _ _

theorem nightly_ends_as_it_says (databases : List Database) :
    EndsAsItSays databases (nightly databases) := by
  intro World tools
  induction databases with
  | nil =>
    intro before
    simp only [nightly, List.foldr, snapshot, Script.run]
    cases answered : (tools.respond .takeSnapshot before).1 with
    | succeeded =>
      exact ⟨fun database listed => (nomatch listed), Performed.first _ _ _ _⟩
    | failed => exact (reportAndEnd_ends_as_it_says [] _ tools _).later _
  | cons database rest restEndsAsItSays =>
    intro before
    simp only [nightly, List.foldr, dumpThenPublish, Script.run]
    cases dumped : (tools.respond (.dumpDatabase database.name database.staging) before).1 with
    | failed => exact (reportAndEnd_ends_as_it_says _ _ tools _).later _
    | succeeded =>
      simp only [Script.run]
      generalize (tools.respond (.dumpDatabase database.name database.staging) before).2
        = afterDump at *
      cases renamed : (tools.respond (.rename database.staging database.published) afterDump).1 with
      | failed => exact ((reportAndEnd_ends_as_it_says _ _ tools _).later _).later _
      | succeeded =>
        generalize (tools.respond (.rename database.staging database.published) afterDump).2
          = afterRename
        have restIsTrue := restEndsAsItSays afterRename
        simp only [nightly] at restIsTrue
        generalize (List.foldr dumpThenPublish snapshot rest).run tools afterRename
          = restRun at *
        obtain ⟨ending, steps⟩ := restRun
        cases ending with
        | failedAndReported failure => exact (Performed.later _ restIsTrue).later _
        | failedAndReportLost failure => exact (Performed.later _ restIsTrue).later _
        | snapshotTaken =>
          refine ⟨?_, (restIsTrue.2.later _).later _⟩
          intro listedDatabase listed
          rcases List.mem_cons.mp listed with rfl | inRest
          · exact ⟨Performed.first _ _ _ _, (Performed.first _ _ _ _).later _⟩
          · exact ⟨((restIsTrue.1 _ inRest).1.later _).later _,
              ((restIsTrue.1 _ inRest).2.later _).later _⟩

/-! ## Second guarantee: a published dump is never a partial one -/

/-- What the script relies on about its commands. `fileAt` reads a file in a
world and `Whole` says that a file's content is a complete dump. -/
structure ToolsBehave {World Content : Type} (tools : Tools Command Reply World)
    (fileAt : World → Path → Option Content) (Whole : Content → Prop) : Prop where
  /-- A dump that reports success has written a whole dump. -/
  dump_succeeded_is_whole : ∀ database into world,
    (tools.respond (.dumpDatabase database into) world).1 = .succeeded →
      ∃ content, fileAt (tools.respond (.dumpDatabase database into) world).2 into
        = some content ∧ Whole content
  /-- A dump writes to its own file only, whether or not it succeeds. -/
  dump_writes_its_file_only : ∀ database into world path, path ≠ into →
    fileAt (tools.respond (.dumpDatabase database into) world).2 path = fileAt world path
  /-- A rename that reports success has put the source in the target's place. -/
  rename_succeeded_moves : ∀ source target world,
    (tools.respond (.rename source target) world).1 = .succeeded →
      fileAt (tools.respond (.rename source target) world).2 target = fileAt world source
  /-- A rename that reports failure has left the target as it was. -/
  rename_failed_keeps_target : ∀ source target world,
    (tools.respond (.rename source target) world).1 = .failed →
      fileAt (tools.respond (.rename source target) world).2 target = fileAt world target
  /-- A rename changes no file but its source and its target. -/
  rename_touches_its_files_only : ∀ source target world path,
    path ≠ source → path ≠ target →
      fileAt (tools.respond (.rename source target) world).2 path = fileAt world path
  /-- The snapshot changes no file. -/
  snapshot_keeps_files : ∀ world path,
    fileAt (tools.respond .takeSnapshot world).2 path = fileAt world path
  /-- The report changes no file. -/
  report_keeps_files : ∀ failure world path,
    fileAt (tools.respond (.reportFailure failure) world).2 path = fileAt world path

/-- A file is acceptable if it is what was there before the run, or a
whole dump. -/
def Acceptable {World Content : Type} (fileAt : World → Path → Option Content)
    (Whole : Content → Prop) (before now : World) (path : Path) : Prop :=
  fileAt now path = fileAt before path ∨
    ∃ content, fileAt now path = some content ∧ Whole content

/-- The contract, as a property of any script for these databases: where
the commands behave, every published dump is acceptable after every step. -/
def KeepsPublishedDumpsWhole (databases : List Database) (script : BackupScript) : Prop :=
  ∀ (World Content : Type) (tools : Tools Command Reply World)
    (fileAt : World → Path → Option Content) (Whole : Content → Prop),
    ToolsBehave tools fileAt Whole →
    ∀ before : World, ∀ step ∈ (script.run tools before).2,
      ∀ database ∈ databases, Acceptable fileAt Whole before step.after database.published

/-- No staging file is also a published file. A list of databases that
breaks this is refused by the theorem below. -/
def StagingApart (databases : List Database) : Prop :=
  ∀ staged ∈ databases, ∀ published ∈ databases, staged.staging ≠ published.published

section KeepingDumpsWhole

variable {World Content : Type} {tools : Tools Command Reply World}
  {fileAt : World → Path → Option Content} {Whole : Content → Prop}

theorem Acceptable.of_same_file {before now later : World} {path : Path}
    (same : fileAt later path = fileAt now path)
    (acceptable : Acceptable fileAt Whole before now path) :
    Acceptable fileAt Whole before later path := by
  unfold Acceptable at *
  rw [same]
  exact acceptable

/-- Every file that `Guarded` picks out is acceptable in this world. -/
def GuardedAcceptable (fileAt : World → Path → Option Content) (Whole : Content → Prop)
    (Guarded : Path → Prop) (before now : World) : Prop :=
  ∀ path, Guarded path → Acceptable fileAt Whole before now path

/-- From any world where the guarded files are acceptable, every step of
the script leaves them acceptable. -/
def KeepsGuarded (tools : Tools Command Reply World)
    (fileAt : World → Path → Option Content) (Whole : Content → Prop)
    (Guarded : Path → Prop) (before : World) (script : BackupScript) : Prop :=
  ∀ start, GuardedAcceptable fileAt Whole Guarded before start →
    ∀ step ∈ (script.run tools start).2,
      GuardedAcceptable fileAt Whole Guarded before step.after

variable {Guarded : Path → Prop} {before : World}

theorem reportAndEnd_keeps_guarded (behave : ToolsBehave tools fileAt Whole)
    (failure : Failure) :
    KeepsGuarded tools fileAt Whole Guarded before (reportAndEnd failure) := by
  intro start startAcceptable step taken
  have afterReport : GuardedAcceptable fileAt Whole Guarded before
      (tools.respond (.reportFailure failure) start).2 :=
    fun path guarded =>
      (startAcceptable path guarded).of_same_file (behave.report_keeps_files _ _ _)
  simp only [reportAndEnd, Script.run] at taken
  rcases List.mem_cons.mp taken with rfl | later
  · exact afterReport
  · cases reportOutcome : (tools.respond (.reportFailure failure) start).1 <;>
      rw [reportOutcome] at later <;> simp [Script.run] at later

theorem snapshot_keeps_guarded (behave : ToolsBehave tools fileAt Whole) :
    KeepsGuarded tools fileAt Whole Guarded before snapshot := by
  intro start startAcceptable step taken
  have afterSnapshot : GuardedAcceptable fileAt Whole Guarded before
      (tools.respond .takeSnapshot start).2 :=
    fun path guarded =>
      (startAcceptable path guarded).of_same_file (behave.snapshot_keeps_files _ _)
  simp only [snapshot, Script.run] at taken
  rcases List.mem_cons.mp taken with rfl | later
  · exact afterSnapshot
  · cases snapshotOutcome : (tools.respond .takeSnapshot start).1 with
    | succeeded => rw [snapshotOutcome] at later; simp [Script.run] at later
    | failed =>
      rw [snapshotOutcome] at later
      exact reportAndEnd_keeps_guarded behave _ _ afterSnapshot step later

/-- The step that carries the guarantee. The staging file is not guarded,
so writing a dump there harms nothing. The rename comes only after a dump
that succeeded, so what it puts in place is whole. -/
theorem dumpThenPublish_keeps_guarded (behave : ToolsBehave tools fileAt Whole)
    (database : Database) (stagingNotGuarded : ¬ Guarded database.staging)
    (next : BackupScript) (nextKeeps : KeepsGuarded tools fileAt Whole Guarded before next) :
    KeepsGuarded tools fileAt Whole Guarded before (dumpThenPublish database next) := by
  intro start startAcceptable step taken
  have afterDump : GuardedAcceptable fileAt Whole Guarded before
      (tools.respond (.dumpDatabase database.name database.staging) start).2 :=
    fun path guarded =>
      (startAcceptable path guarded).of_same_file
        (behave.dump_writes_its_file_only _ _ _ _
          (fun isStaging => stagingNotGuarded (isStaging ▸ guarded)))
  have dumpIsWhole := behave.dump_succeeded_is_whole database.name database.staging start
  simp only [dumpThenPublish, Script.run] at taken
  generalize (tools.respond (.dumpDatabase database.name database.staging) start).2
    = dumped at *
  cases dumpOutcome : (tools.respond (.dumpDatabase database.name database.staging) start).1 with
  | failed =>
    rw [dumpOutcome] at taken
    rcases List.mem_cons.mp taken with rfl | later
    · exact afterDump
    · exact reportAndEnd_keeps_guarded behave _ _ afterDump step later
  | succeeded =>
    rw [dumpOutcome] at taken
    obtain ⟨content, stagedContent, contentWhole⟩ := dumpIsWhole dumpOutcome
    have renameMoves := behave.rename_succeeded_moves database.staging database.published dumped
    have renameKeeps := behave.rename_failed_keeps_target database.staging database.published dumped
    have renameElsewhere :=
      behave.rename_touches_its_files_only database.staging database.published dumped
    have afterRename : GuardedAcceptable fileAt Whole Guarded before
        (tools.respond (.rename database.staging database.published) dumped).2 := by
      intro path guarded
      have notStaging : path ≠ database.staging :=
        fun isStaging => stagingNotGuarded (isStaging ▸ guarded)
      by_cases isPublished : path = database.published
      · subst isPublished
        cases renameOutcome :
            (tools.respond (.rename database.staging database.published) dumped).1 with
        | succeeded =>
          exact Or.inr ⟨content, (renameMoves renameOutcome).trans stagedContent, contentWhole⟩
        | failed =>
          exact (afterDump _ guarded).of_same_file (renameKeeps renameOutcome)
      · exact (afterDump path guarded).of_same_file (renameElsewhere path notStaging isPublished)
    simp only [Script.run] at taken
    rcases List.mem_cons.mp taken with rfl | later
    · exact afterDump
    · cases renameOutcome :
          (tools.respond (.rename database.staging database.published) dumped).1 with
      | failed =>
        rw [renameOutcome] at later
        rcases List.mem_cons.mp later with rfl | afterwards
        · exact afterRename
        · exact reportAndEnd_keeps_guarded behave _ _ afterRename step afterwards
      | succeeded =>
        rw [renameOutcome] at later
        rcases List.mem_cons.mp later with rfl | afterwards
        · exact afterRename
        · exact nextKeeps _ afterRename step afterwards

end KeepingDumpsWhole

theorem nightly_keeps_published_dumps_whole (databases : List Database)
    (stagingApart : StagingApart databases) :
    KeepsPublishedDumpsWhole databases (nightly databases) := by
  intro World Content tools fileAt Whole behave before step taken database listed
  let Guarded : Path → Prop := fun path => ∃ other ∈ databases, path = other.published
  have keeps : ∀ someDatabases : List Database,
      (∀ listedDatabase ∈ someDatabases, listedDatabase ∈ databases) →
      KeepsGuarded tools fileAt Whole Guarded before (nightly someDatabases) := by
    intro someDatabases
    induction someDatabases with
    | nil => exact fun _ => snapshot_keeps_guarded behave
    | cons first rest restKeeps =>
      intro allListed
      exact dumpThenPublish_keeps_guarded behave first
        (fun ⟨other, otherListed, same⟩ =>
          stagingApart first (allListed first List.mem_cons_self) other otherListed same)
        _ (restKeeps fun listedDatabase inRest =>
          allListed listedDatabase (List.mem_cons_of_mem _ inRest))
  exact keeps databases (fun _ isListed => isListed) before (fun _ _ => Or.inl rfl)
    step taken database.published ⟨database, listed, rfl⟩

end ScriptsInLean.DumpThenPublish
