import MLSeries
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ContDiff.Bounds

namespace OnePatch.Midpoint
open Filter Set Metric Complex MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5800
variable {Z F : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/- A Cauchy estimate at any interior point, using the free distance to the boundary. -/
omit [FiniteDimensional ℂ Z] [FiniteDimensional ℂ F] in
theorem inner_cauchy {g : Z → F} {R s M : ℝ} (hs : s < R) (hM : 0 ≤ M)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hm : ∀ z ∈ ball 0 R, ‖g z‖ ≤ M)
    {z : Z} (hz : z ∈ ball 0 s) : ‖fderiv ℂ g z‖ ≤ M / ((R-s)/2) := by
  let L := fun w : Z => z + w
  have hl : MapsTo L (ball 0 (R-s)) (ball 0 R) := by
    intro w hw
    rw [mem_ball_zero_iff] at hz hw ⊢
    exact (norm_add_le z w).trans_lt (by linarith)
  have hd := hg.comp (show Differentiable ℂ L by unfold L; fun_prop).differentiableOn hl
  have ht := cauchy_fderiv_ball (sub_pos.mpr hs) hM hd (fun w hw => hm _ (hl hw))
    (mem_ball_self (half_pos (sub_pos.mpr hs)))
  have hgz := hg.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hs.le hz))
  have h : HasFDerivAt (g ∘ L) (fderiv ℂ g z) 0 := by
    have he : HasFDerivAt L (ContinuousLinearMap.id ℂ Z) 0 :=
      (hasFDerivAt_id (𝕜 := ℂ) (0:Z)).const_add z
    have hg' : HasFDerivAt g (fderiv ℂ g z) (L 0) := by simpa [L] using hgz.hasFDerivAt
    exact hg'.comp 0 he
  rw [h.fderiv] at ht
  exact ht

omit [FiniteDimensional ℂ Z] in
theorem line_derivative {g : Z → F} {R : ℝ} (hg : DifferentiableOn ℂ g (ball 0 R))
    (w v : Z) {r : ℝ} (hr : 0 < r) (hi : ‖w‖ + r * ‖v‖ < R) :
    fderiv ℂ g w v =
      (2 * ↑Real.pi * I)⁻¹ • ∫ θ in Icc 0 (2 * Real.pi),
        (circleMap 0 r θ * I * circleMap 0 r θ ^ (-2:ℤ)) • g (w + circleMap 0 r θ • v) := by
  haveI := FiniteDimensional.complete ℂ F
  let L := fun t : ℂ => w + t • v
  have hl : MapsTo L (closedBall 0 r) (ball 0 R) := by
    intro t ht
    rw [mem_closedBall_zero_iff] at ht
    rw [mem_ball_zero_iff]
    exact (norm_add_le w (t • v)).trans_lt (by rw [norm_smul]; exact lt_of_le_of_lt (by gcongr) hi)
  have hd := hg.comp (show Differentiable ℂ L by unfold L; fun_prop).differentiableOn hl
  have hgz := hg.differentiableAt (isOpen_ball.mem_nhds
    (show w ∈ ball 0 R from mem_ball_zero_iff.mpr
      (lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg hr.le (norm_nonneg v))) hi)))
  have hL : HasDerivAt L v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℂ)).smul_const v).const_add w)
  have h := hgz.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL (by simp [L])
  rw [← h.deriv,Complex.deriv_eq_smul_circleIntegral hr
    (hd.diffContOnCl_ball (Subset.refl _)),circleIntegral_def_Icc]
  simp only [deriv_circleMap,sub_zero,smul_smul,Function.comp_apply,L]

end
end OnePatch.Midpoint

