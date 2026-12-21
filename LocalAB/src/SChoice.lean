import STScale

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Midpoint OnePatch.Angular.Calculus.Realization
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6500

namespace SprayPatch

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem choose_scale {Y : Type} [TopologicalSpace Y] [Zero Y] {ρ : ℝ}
    {P : ℝ × Y → Prop} (hρ : 0 < ρ) (h : ∀ᶠ z in 𝓝 0, P z) :
    ∃ ε : ℝ, 0 < ε ∧ ε < ρ ∧ ∀ᶠ z in 𝓝 0, P (ε,z) := by
  obtain ⟨U,hU,W,hW,sub⟩ := mem_nhds_prod_iff.mp
    (show {z | P z} ∈ 𝓝 ((0 : ℝ), (0 : Y)) from h)
  have he : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ U ∧ e < ρ ∧ 0 < e :=
    Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds hU)
      (Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hρ)) self_mem_nhdsWithin)
  obtain ⟨e,he,hle,hpos⟩ := he.exists
  refine ⟨e,hpos,hle,?_⟩
  filter_upwards [hW] with z hz
  exact sub (show (e,z) ∈ U ×ˢ W from ⟨he,hz⟩)

def slopeChart (J : (ℝ × Z) ≃L[ℝ] Plane) : (ℝ × Z) ≃L[ℝ] (Fin 2 → ℝ) :=
  (J.trans (EuclideanSpace.basisFun (Fin 2) ℝ).repr.toContinuousLinearEquiv).trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ))

theorem slopeChart_eq (J : (ℝ × Z) ≃L[ℝ] Plane) (y : ℝ × Z) :
    slopeFrame (EuclideanSpace.basisFun (Fin 2) ℝ) (slopeChart J y) = J y :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).repr.symm_apply_apply (J y)

theorem plane_identification [FiniteDimensional ℝ Z] (dim : Module.finrank ℝ Z = 1) :
    Nonempty ((ℝ × Z) ≃L[ℝ] Plane) := by
  exact ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod,Plane,dim])⟩

end SprayPatch

end
end OnePatch.Physical.Geometry.Contour
