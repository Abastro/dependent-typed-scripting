/-!
# Scaffold check

A trivial theorem that confirms the toolchain builds. The mechanised
model of the design note will replace this file.
-/

namespace Proof

theorem add_comm' (a b : Nat) : a + b = b + a := Nat.add_comm a b

end Proof
