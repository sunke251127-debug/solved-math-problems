import Patterns
import Lean.Util.CollectAxioms

/-!
# Batch axiom audit for local feedback

Lean's own collector gives the reachable constants and the union
of all axioms. Reverse edges from checked declarations give witnesses
for individual dependencies. For each resulting group, Lean's collector
verifies its complete union again with a fresh visited set. The final
comparison with the reviewed profiles is made by check_axioms.py.

This script is a client of the kernel environment, outside the proof.
Run it in the Lean directory after building Patterns.
-/

open Lean

namespace BatchAudit

private def scan (env : Environment) (roots : Array Name) : CollectAxioms.State :=
  ((roots.forM CollectAxioms.collect).run env).run {} |>.2

private abbrev Graph := Std.HashMap Name (List Name)

/-- Include only dependencies that Lean's collector follows. -/
private def children (ci : ConstantInfo) : Array Name :=
  let types := ci.type.getUsedConstants
  match ci with
  | .quotInfo _   => #[]
  | .inductInfo v => types ++ v.ctors.toArray
  | .thmInfo v    => types ++ v.value.getUsedConstants
  | .defnInfo v   => types ++ v.value.getUsedConstants
  | .opaqueInfo v => types ++ v.value.getUsedConstants
  | _             => types

private def callers (env : Environment) (s : NameSet) : Graph := Id.run do
  let mut edges : Graph := {}
  let kernel := env.checked.get
  for u in s do
    if let some ci := kernel.find? u then
      for v in children ci do
        edges := edges.alter v (fun old => some (u :: old.getD []))
  return edges

private def reachable (g : Graph) (start : Name) : Std.HashSet Name := Id.run do
  let mut todo := [start]
  let mut seen : Std.HashSet Name := {}
  -- A shortest path uses each key at most once, even in a cycle.
  for _ in [0:g.size+1] do
    if todo.isEmpty then break
    let mut next : List Name := []
    for u in todo do
      unless seen.contains u do
        seen := seen.insert u
        next := (g.getD u []) ++ next
    todo := next
  return seen

private def report (env : Environment) (roots : Array Name) : IO Unit := do
  let scanAll := scan env roots
  let graph := callers env scanAll.visited
  let axs := scanAll.axioms.qsort Name.lt
  let used := axs.map (reachable graph)
  let mut groups : Std.HashMap (List Name) (Array Name) := {}
  let mut rows : Array String := #[]
  for name in roots do
    unless (env.checked.get.find? name).isSome do
      throw (IO.userError s!"Declaration missing from kernel environment {name}")
    let mut deps := #[]
    for ax in axs, hits in used do
      if hits.contains name then deps := deps.push ax
    groups := groups.alter deps.toList fun old => some ((old.getD #[]).push name)
    if deps.isEmpty then
      rows := rows.push s!"'{name}' does not depend on any axioms"
    else
      rows := rows.push s!"'{name}' depends on axioms: {deps.toList}"
  -- Every reported axiom has a path from each declaration in its group.
  -- The fresh scan bounds all declarations in the group from above.
  for (deps,names) in groups do
    let actual := (scan env names).axioms.qsort Name.lt
    unless actual.toList == deps do
      throw (IO.userError s!"Group check failed at {names[0]!}")
  for line in rows do IO.println line

run_cmd do
  let prefixText := "#print axioms "
  let mut names := #[]
  for line in (← IO.FS.readFile "Audit.lean").splitOn "\n" do
    if line.startsWith prefixText then
      names := names.push (line.drop prefixText.length).toString.trimAscii.toString.toName
  if names.isEmpty then throwError "Empty audit"
  report (← getEnv) names

end BatchAudit
