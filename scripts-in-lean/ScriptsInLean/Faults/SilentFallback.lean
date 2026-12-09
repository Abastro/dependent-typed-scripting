import ScriptsInLean.DumpThenPublish

/-!
# Planted fault `silent-fallback`: a failure that ends as reported with no report sent

The script below differs from `snapshot` in one place: when the snapshot
fails it ends as "failed and reported" without performing the report. This
is the shape of a report function that returns normally when no alert
address is set. The theorem shows that the contract `EndsAsItSays` is false
for it.

With no databases, `nightly []` is `snapshot`, so this is the whole script
with one branch changed.
-/

namespace ScriptsInLean.DumpThenPublish.Faults

/-- The fault: the failure branch claims a report and sends none. -/
def snapshotThatSkipsTheReport : BackupScript :=
  .perform .takeSnapshot fun
    | .succeeded => .finish .snapshotTaken
    | .failed => .finish (.failedAndReported .snapshotFailed)

/-- A night on which every command fails. The world has nothing in it. -/
def nightEverythingFails : Tools Command Reply Unit where
  respond _ _ := (.failed, ())

/-- The contract catches the fault. -/
theorem skipping_the_report_breaks_the_guarantee :
    ¬ EndsAsItSays [] snapshotThatSkipsTheReport := by
  intro endsAsItSays
  have claimed := endsAsItSays Unit nightEverythingFails ()
  simp [snapshotThatSkipsTheReport, Script.run, nightEverythingFails, EndingIsTrue,
    Performed] at claimed

end ScriptsInLean.DumpThenPublish.Faults
