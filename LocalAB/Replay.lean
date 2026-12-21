import Lean
import Lean.Replay

/-! Recheck the mathematical modules with the Lean kernel against only
the external imports. Each module file is read as data. The base
environment contains no declarations from the project. -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if args.isEmpty then throw (IO.userError "No modules supplied")
  let names := args.map String.toName
  let mut imports : Array Import := #[]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  let mut thms := 0
  for n in names do
    let (data, _) ← readModuleData (← findOLean n)
    for i in data.imports do
      unless names.contains i.module || imports.any (fun j => j.module == i.module) do
        imports := imports.push i
    for c in data.constants do
      if c.isUnsafe || c.isPartial then
        skipped := skipped + 1
        continue
      if c.isAxiom then throw (IO.userError s!"Local axiom {c.name}")
      if c.isTheorem then thms := thms + 1
      if let some d := cs[c.name]? then
        unless d.type == c.type && d.value? == c.value? && d.levelParams == c.levelParams do throw (IO.userError s!"Conflicting declarations {c.name}")
      cs := cs.insert c.name c
    IO.println s!"Input {n}   {data.constants.size} entries"
  let env ← importModules imports {} 0
  for n in names do
    if env.header.moduleNames.contains n then
      throw (IO.userError s!"Local module {n} present before replay")
  let mut fresh := cs
  for (n, c) in cs.toList do
    if let some d := env.find? n then
      unless d.type == c.type && d.value? == c.value? && d.levelParams == c.levelParams do throw (IO.userError s!"Conflict with external declaration {n}")
      fresh := fresh.erase n
  IO.println s!"External direct imports {imports.size}"
  IO.println s!"Theorem entries, including generated and private lemmas {thms}"
  IO.println s!"Generated unsafe or partial entries skipped by Lean replay {skipped}"
  IO.println s!"Replaying {fresh.size} distinct fresh declarations"
  let result ← Environment.replay fresh env
  for (n, _) in fresh.toList do
    unless result.contains n do throw (IO.userError s!"Missing after replay {n}")
  IO.println "PASS. Lean kernel replay completed."

