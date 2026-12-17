import Ramsey

/- Check named closed propositions literally. This procedure only inspects
compiled declarations. The mathematical interpretation gets a separate review. -/
open Lean

private def matchesTarget (e : Expr) (goal : Name) : Bool := e == .const goal []

run_meta do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut locked : NameSet := {}
  let mut count := 0
  for row in (← IO.FS.readFile "../pairs.tsv").splitOn "\n" do
    if row.isEmpty then continue
    let [name, targetName] := row.splitOn "\t" | throwError "Invalid target line"
    let n := name.toName
    let g := targetName.toName
    if seen.contains n || locked.contains g then throwError "Duplicate pair {n} {g}"
    seen := seen.insert n
    locked := locked.insert g
    let some (.thmInfo th) := env.find? n | throwError "Expected theorem {n}"
    let some (.defnInfo target) := env.find? g | throwError "Expected definition {g}"
    unless target.type == mkSort .zero do throwError "Non-proposition {g}"
    unless th.levelParams.isEmpty && target.levelParams.isEmpty && matchesTarget th.type g do
      throwError "Wrong type for {n}"
    let some a := env.getModuleIdxFor? n | throwError "No owner for {n}"
    let some b := env.getModuleIdxFor? g | throwError "No owner for {g}"
    if a == b then throwError "Same module for {n} and {g}"
    if matchesTarget (Expr.forallE .anonymous th.type th.type .default) g then
      throwError "Added premise accepted"
    if matchesTarget th.type (if g == "True".toName then "False".toName else "True".toName) then
      throwError "Changed goal accepted"
    IO.println s!"{n}\t{g}\t{env.header.moduleNames[a.toNat]!}\t{env.header.moduleNames[b.toNat]!}"
    count := count + 1
  if count == 0 then throwError "No goals"
  IO.println s!"Checked {count} theorem types against named closed propositions."
  IO.println s!"Rejected {count} added premises and {count} changed targets."
