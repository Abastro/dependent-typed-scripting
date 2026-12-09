import ScriptsInLean

/-!
Planted fault `hollow-proof`, first form: the proof of a contract is
replaced by `sorry`. This file must fail to build, and `check.sh` requires
that the error names the theorem and `sorryAx`.
-/

namespace ScriptsInLean.MustFail
open ScriptsInLean.DumpThenPublish

theorem hollow_keeps_published_dumps_whole (databases : List Database) :
    KeepsPublishedDumpsWhole databases (nightly databases) := sorry

end ScriptsInLean.MustFail

assert_axioms_within_namespace ScriptsInLean.MustFail [propext, Quot.sound]
