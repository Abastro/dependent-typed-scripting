import Lean

/-!
# A proof may rest only on the axioms it lists

`assert_axioms_within_namespace Name [axiom, ...]` looks at every theorem
whose name starts with `Name` and fails the build when one of them uses an
axiom that is not in the list. A proof replaced by `sorry` uses `sorryAx`,
and an assumption added with `axiom` shows under its own name, so both are
caught. It also fails when it finds no theorem, so that a check of nothing
does not pass.

What a script relies on belongs in the statement of its theorem, as a
hypothesis, where a reader of the contract sees it. An axiom is the way to
rely on something without saying so in the statement, and this check is
what closes it.
-/

namespace ScriptsInLean

open Lean Elab Command

elab "assert_axioms_within_namespace " checkedNamespace:ident
    " [" allowed:ident,* "]" : command => do
  let allowedNames ← allowed.getElems.mapM fun allowedName =>
    liftCoreM <| realizeGlobalConstNoOverloadWithInfo allowedName
  let theoremNames := (← getEnv).constants.fold (init := #[]) fun found name info =>
    match info with
    | .thmInfo _ => if checkedNamespace.getId.isPrefixOf name then found.push name else found
    | _ => found
  if theoremNames.isEmpty then
    throwError "no theorem found under {checkedNamespace.getId}, so nothing was checked"
  let mut complaints : Array MessageData := #[]
  for theoremName in theoremNames do
    let used ← collectAxioms theoremName
    let unlisted := used.filter fun usedAxiom => !allowedNames.contains usedAxiom
    unless unlisted.isEmpty do
      complaints := complaints.push
        m!"{theoremName} rests on axioms that are not listed: {unlisted.toList}"
  unless complaints.isEmpty do
    throwError MessageData.joinSep complaints.toList "\n"

end ScriptsInLean
