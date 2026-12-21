import Lean
import Lean.Util.CollectAxioms

/-! A dependency check that distinguishes the standalone local
proofs from the combined first-contact argument. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `ABPatch }] {} 0
  let root := "OnePatch.Physical.Geometry.Contour."
  let angular := ["FrameTransport.tensor_joint_at_mark",
                  "ContactChart.Adapted.angular_germ"]
  let side := ["FrameTransport.weighted_extension",
               "FrameTransport.tensor_contact_of_extension",
               "FrameTransport.tensor_cross_of_extension"]
  let global := ["FrameTransport.tensor_cross", "FrameTransport.tensor_contact",
                 "Iₘ_kernel_of_dim_ge_three", "Iₘ_injective_of_dim_ge_three",
                 "I₀_injective_of_dim_ge_three"]
  for (targets,required,excluded) in
      [(["theoremA", "theoremA_scalar"], angular, side ++ global),
       (["theoremB", "theoremB_scalar", "theoremB_fibre", "theoremB_scalar_fibre",
         "theoremB_patch", "theoremB_scalar_patch"], side, angular ++ global)] do
    for suffix in targets do
      let name := (root ++ "LocalAtlas." ++ suffix).toName
      unless env.contains name do throw (IO.userError s!"Missing {name}")
      let (_, s) := ((CollectAxioms.collect name).run env).run {}
      for h in required do
        unless s.visited.contains (root ++ h).toName do
          throw (IO.userError s!"Expected {h} in dependencies of {name}")
      for h in excluded do
        if s.visited.contains (root ++ h).toName then
          throw (IO.userError s!"Unexpected {h} in dependencies of {name}")
      IO.println s!"PASS {name}"
    IO.println s!"Required {required}"
    IO.println s!"Excluded {excluded}"
  IO.println "PASS. Local proof dependencies verified."
