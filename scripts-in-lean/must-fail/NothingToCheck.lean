import ScriptsInLean

/-!
The axiom check is pointed at a namespace with no theorem in it. This file
must fail to build: a check that looked at nothing must not pass.
-/

assert_axioms_within_namespace ScriptsInLean.NoSuchNamespace [propext]
