import Lean
import Lean.Util.CollectAxioms

/-!
Audit every safe project declaration with Lean's CollectAxioms, sharing the
visited set across the entire project. To report each new public name
separately, invert the dependency graph once and propagate the reachable
names from each axiom. This avoids repeated walks through Mathlib and
handles cycles between inductives and constructors.

Pass the number of prerequisite modules before the ordered module names.
-/
open Lean

private abbrev Users := Std.HashMap Name (List Name)

/-- These edges follow Lean.Util.CollectAxioms on the kernel declarations. -/
private def directUses (d : ConstantInfo) : Array Name :=
  match d with
  | .axiomInfo _ | .quotInfo _ => #[]
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray
  | .ctorInfo v => v.type.getUsedConstants
  | .recInfo v => v.type.getUsedConstants
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants

private def reverseGraph (env : Environment) (names : NameSet) : IO Users := do
  let mut index : Users := {}
  for n in names do
    let some d := env.checked.get.find? n | throw (IO.userError s!"Unknown dependency {n}")
    for dep in directUses d do
      index := index.alter dep (fun ns => some (n :: ns.getD []))
  return index

private partial def visit (index : Users) (seen : Std.HashSet Name) (todo : List Name) :
    Std.HashSet Name :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then visit index seen rest
    else visit index (seen.insert n) ((index.getD n []).reverseAux rest)

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let some first := args.head? | throw (IO.userError "Missing prerequisite count")
  let some prior := first.toNat? | throw (IO.userError "Invalid prerequisite count")
  let names := args.tail.map String.toName
  unless prior < names.length do throw (IO.userError "No new modules")
  let env ← importModules ((names.map fun n => { module := n }).toArray) {} 0
  let mut seen : NameSet := {}
  let mut state : CollectAxioms.State := {}
  let mut count := 0
  let mut reports : Array (Name × Array Name) := #[]
  for n in names, k in [:names.length] do
    if seen.contains n then throw (IO.userError s!"Repeated module {n}")
    let some i := env.getModuleIdx? n | throw (IO.userError s!"Missing module {n}")
    let data := env.header.moduleData[i]!
    for dep in data.imports do
      unless dep.module == `Init || (`Mathlib).isPrefixOf dep.module || seen.contains dep.module do
        throw (IO.userError s!"Unexpected or out-of-order import {dep.module} in {n}")
    let mut entries := #[]
    for d in data.constants do
      if d.isUnsafe || d.isPartial then continue
      if d.isAxiom then throw (IO.userError s!"Local axiom {d.name}")
      let (_, next) := ((CollectAxioms.collect d.name).run env).run state
      state := next
      count := count + 1
      if k ≥ prior && !d.name.isInternalOrNum && !isPrivateName d.name then
        entries := entries.push d.name
    if k ≥ prior then reports := reports.push (n,entries)
    seen := seen.insert n
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throw (IO.userError s!"Unexpected dependency {ax}")
  let index ← reverseGraph env state.visited
  let uses := state.axioms.map fun ax => (ax, visit index {} [ax])
  let mut publicCount := 0
  for (n, entries) in reports do
    IO.println s!"Module {n}"
    for c in entries do
      let deps := uses.filterMap fun (ax, cs) => if cs.contains c then some ax else none
      if deps.isEmpty then
        IO.println s!"'{c}' does not depend on any axioms"
      else
        IO.println s!"'{c}' depends on axioms: {deps.toList}"
      publicCount := publicCount + 1
  IO.println s!"Modules inspected {names.length}"
  IO.println s!"Safe entries inspected {count}"
  IO.println s!"Public entries in new modules {publicCount}"
  IO.println s!"Axioms {state.axioms}"
  IO.println "PASS. All project dependencies checked."
