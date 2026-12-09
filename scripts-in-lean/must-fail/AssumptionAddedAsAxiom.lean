import ScriptsInLean

/-!
Planted fault `hollow-proof`, second form: something the script relies on
is added as an axiom, where the statement of the contract does not show
it. Here the axiom says that a dump never fails. This file must fail to
build, and `check.sh` requires that the error names the theorem and the
axiom.
-/

namespace ScriptsInLean.MustFail
open ScriptsInLean.DumpThenPublish

axiom dump_never_fails {World : Type} (tools : Tools Command Reply World)
    (database : String) (into : Path) (world : World) :
    (tools.respond (.dumpDatabase database into) world).1 = .succeeded

theorem first_dump_always_succeeds {World : Type} (tools : Tools Command Reply World)
    (database : Database) (before : World) :
    Performed ((nightly [database]).run tools before).2
      (.dumpDatabase database.name database.staging) .succeeded := by
  have succeeded := dump_never_fails tools database.name database.staging before
  simp only [nightly, List.foldr, dumpThenPublish, Script.run]
  rw [← succeeded]
  exact Performed.first _ _ _ _

end ScriptsInLean.MustFail

assert_axioms_within_namespace ScriptsInLean.MustFail [propext, Quot.sound]
