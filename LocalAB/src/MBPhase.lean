import SlopeExtension
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Quantitative phase estimates for the bounded frequency integral. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Set OnePatch.Physical.Geometry.Contour
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

variable {p : ℕ}

/-- Complex-linear extension of the negative imaginary Fourier phase. -/
def bandPhase (η : Fin p → ℝ) : (Fin p → ℂ) →L[ℂ] ℂ :=
  ∑ i, ((η i : ℂ) * (-Complex.I)) •
    (ContinuousLinearMap.proj i : (Fin p → ℂ) →L[ℂ] ℂ)

theorem bandPhase_apply (η : Fin p → ℝ) (z : Fin p → ℂ) :
    bandPhase η z = ∑ i, ((η i : ℂ) * (-Complex.I)) * z i := by
  simp [bandPhase, ContinuousLinearMap.sum_apply]

theorem bandPhase_norm (η : Fin p → ℝ) :
    ‖bandPhase η‖ ≤ (p : ℝ) * ‖η‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [bandPhase_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin p, ‖η‖ * ‖z‖ := by
      apply Finset.sum_le_sum
      intro i _
      simp only [norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, mul_one]
      exact mul_le_mul (norm_le_pi_norm η i) (norm_le_pi_norm z i)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

theorem bandPhase_cont : Continuous (bandPhase (p := p)) := by
  unfold bandPhase
  fun_prop

theorem bandPhase_real (η x : Fin p → ℝ) :
    bandPhase η (realAngles x) = ((∑ i, η i * x i : ℝ) : ℂ) * (-Complex.I) := by
  simp [bandPhase_apply, realAngles, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum,
    mul_assoc, mul_comm, mul_left_comm]

theorem bandPhase_growth {η : Fin p → ℝ} {R r : ℝ} {z : Fin p → ℂ}
    (hη : ‖η‖ ≤ R) (hz : ‖z‖ ≤ r) :
    ‖Complex.exp (bandPhase η z)‖ ≤ Real.exp ((p : ℝ) * R * r) := by
  rw [Complex.norm_exp, Real.exp_le_exp]
  apply (Complex.re_le_norm _).trans
  apply ((bandPhase η).le_opNorm z).trans
  have hR := (norm_nonneg _).trans hη
  exact mul_le_mul ((bandPhase_norm η).trans
    (mul_le_mul_of_nonneg_left hη (by positivity))) hz (norm_nonneg _) (by positivity)

/-- On real inputs the exponential costs no growth factor. -/
theorem bandPhase_lip {η : Fin p → ℝ} {R : ℝ}
    (hη : ‖η‖ ≤ R) (x y : Fin p → ℝ) :
    ‖Complex.exp (bandPhase η (realAngles x)) -
      Complex.exp (bandPhase η (realAngles y))‖ ≤ (p : ℝ) * R * ‖x - y‖ := by
  have hm (t : Fin p → ℝ) : bandPhase η (realAngles t) ∈ {c : ℂ | c.re ≤ 0} := by
    simp [bandPhase_real]
  have he (w : ℂ) (hw : w ∈ {c : ℂ | c.re ≤ 0}) : ‖Complex.exp w‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    exact hw
  apply ((convex_halfSpace_re_le 0).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w _ => (Complex.hasDerivAt_exp w).hasDerivWithinAt) he (hm y) (hm x)).trans
  rw [one_mul, ← map_sub]
  apply ((bandPhase η).le_opNorm _).trans
  have hR := (norm_nonneg _).trans hη
  apply mul_le_mul ((bandPhase_norm η).trans
    (mul_le_mul_of_nonneg_left hη (by positivity))) _ (norm_nonneg _) (by positivity)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  simpa only [realAngles, Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real]
    using norm_le_pi_norm (x - y) i

end
end OnePatch.Midpoint
