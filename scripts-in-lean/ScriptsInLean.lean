import ScriptsInLean.Script
import ScriptsInLean.ListedAxioms
import ScriptsInLean.DumpThenPublish
import ScriptsInLean.RunDumpStage
import ScriptsInLean.Faults.PublishWithoutLooking
import ScriptsInLean.Faults.SilentFallback

/-!
Everything proved in this library rests on two of Lean's standard axioms, `propext` and `Quot.sound`, and
on nothing else. What a script assumes about the world is a hypothesis in
the statement of its theorem.
-/

assert_axioms_within_namespace ScriptsInLean [propext, Quot.sound]
