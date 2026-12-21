import IRTimeShift
import Mathlib.Analysis.Calculus.Deriv.Slope
namespace OnePatch.Physical.Geometry.Contour.RayBall
open Set Filter Topology Function Metric OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Projection OnePatch.Ray Glancing
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : Frame E} {φ : ℝ × (E × E) → E × E} {R : ℝ}

variable {ρ : E → ℝ} {O : Set E} {z : E × E}

/-- The entry is strictly inward, with the defining function negative inside. -/
theorem inward_entry (hs : ContDiff ℝ ∞ φ) (hρ : ContDiff ℝ ∞ ρ)
    (h : StrictZeros (fun y => ρ (φ y).1) z)
    (hz : Segment φ ρ z (times φ ρ z))
    (hd : HasDerivAt (fun t => φ (t,z)) (geodesicField g (entry φ ρ z)) (times φ ρ z).1) :
    along g ρ (entry φ ρ z) < 0 := by
  let B := fun y => ρ (φ y).1
  have hs' : ContDiff ℝ ∞ B := hρ.comp hs.fst
  obtain ⟨c,hc⟩ := hz.critical hs hρ
  have hn := hc.transverse hs' h (hz.1.trans hz.2.1).ne
  let a := (times φ ρ z).1
  let b := (times φ ρ z).2
  have dd := deriv_normal hs' a z
  have de : normal B (a,z) = along g ρ (entry φ ρ z) :=
    dd.unique ((hρ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a hd.fst)
  rw [← de]
  apply lt_of_le_of_ne _ hn
  have ht := (hasDerivAt_iff_tendsto_slope.mp dd).mono_left (nhdsGT_le_nhdsNE a)
  refine le_of_tendsto ht ?_
  have hab : a < b := hz.1.trans hz.2.1
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hab)] with t ht hu
  rw [slope_def_field]
  have hz' : B (a,z) = 0 := hz.2.2.1
  rw [hz',sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (hz.2.2.2.2 t ⟨ht,hu⟩).le (sub_nonneg.mpr (le_of_lt ht))


end
end OnePatch.Physical.Geometry.Contour.RayBall
