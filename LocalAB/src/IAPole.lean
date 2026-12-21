import ChordAngular
import Mathlib.Topology.MetricSpace.HausdorffDimension

namespace OnePatch.Physical.Geometry.Contour

open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A smooth curve of frame velocities admits a common omitted pole.
Otherwise its real cone would fill the ambient three-space. -/
theorem missing_pole [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E = 3)
    (v : ℝ → E) (hv : ContDiff ℝ ∞ v) :
    ∃ p : Vel E, ∀ t, v t ≠ p.val := by
  let F := fun z : ℝ × ℝ => z.1 • v z.2
  have hs : ContDiff ℝ 1 F :=
    (contDiff_fst.smul (hv.comp contDiff_snd)).of_le (by simp)
  have lt : Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ E := by
    rw [Module.finrank_prod,Module.finrank_self,dim]
    decide
  obtain ⟨x,hx⟩ := (hs.dense_compl_range_of_finrank_lt_finrank lt).nonempty
  have hx0 : x ≠ 0 := by
    intro h
    exact hx ⟨(0,0),by simp [F,h]⟩
  let p : Vel E := ⟨‖x‖⁻¹ • x, by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]⟩
  refine ⟨p,fun t ht => hx ⟨(‖x‖,t),?_⟩⟩
  change ‖x‖ • v t = x
  rw [ht]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hx0) x

end
end OnePatch.Physical.Geometry.Contour
