import Patterns

/-!
Check the declarations behind the audit against Lean's compiled environment.
The names come from Lean, including nested namespaces and attributes.
The source prefix at Lean's selected identifier distinguishes a written
theorem, lemma or theorem alias from generated projections and equations.

Run from the project directory, as for the other tests.
-/

open Lean

run_cmd do
  let env ← getEnv
  let lines := (← IO.FS.readFile "Audit.lean").splitOn "\n"
  let request := "#print axioms "
  let mut listed : Std.HashSet String := {}
  for line in lines do
    if line.startsWith request then
      listed := listed.insert (line.drop request.length).toString.trimAscii.toString
  let names := env.constants.fold (fun r n ci =>
    if (ci matches .thmInfo _) && (`Patterns).isPrefixOf n && !n.isInternal
    then r.push n else r) (#[] : Array Name)
  let mut sources : Std.HashMap Name (Array String) := {}
  let mut found : Std.HashSet String := {}
  for n in names do
    let some ranges ← findDeclarationRanges? n | continue
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless sources.contains mod do
      let path := (mod.toString.replace "." "/") ++ ".lean"
      sources := sources.insert mod ((← IO.FS.readFile path).splitOn "\n").toArray
    let pos := ranges.selectionRange.pos
    let source := sources[mod]!
    let line := source[pos.line-1]!
    let prefixText := (line.take pos.column).toString.trimAscii.toString
    let named : Bool := ["theorem", "lemma", "alias"].any fun k =>
      prefixText == k || prefixText.endsWith (" " ++ k)
    unless named do continue
    found := found.insert n.toString
  if found.isEmpty then throwError "No public theorem declarations located"
  let missing := found.toList.filter fun n => !listed.contains n
  let extra := listed.toList.filter fun n => !found.contains n
  unless missing.isEmpty do throwError "Missing from Audit.lean: {missing}"
  unless extra.isEmpty do throwError "Unrecognized theorem names in Audit.lean: {extra}"
  IO.println s!"{found.size} public theorem declarations matched to Audit.lean."
