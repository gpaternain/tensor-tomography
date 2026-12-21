import MBDerivative
import MBReal

/-! Entire approximants by spectral truncation, with uniform control of
both complex growth and the real approximation error. -/
namespace OnePatch.Midpoint
open MeasureTheory Set OnePatch.Physical.Geometry.Contour
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

variable {p : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {f : (Fin p → ℝ) → H} {R : ℝ}

theorem band_truncation {k : ℝ} {g : (Fin p → ℝ) → ℝ}
    (hR : 0 ≤ R) (hf : Integrable f) (hk : 0 ≤ k) (hg : Integrable g)
    (hg0 : ∀ η, 0 ≤ g η) (hfg : ∀ η, R < ‖η‖ → ‖f η‖ ≤ k * g η) :
    let F := bandIntegral ((Metric.closedBall 0 R).indicator f)
    Differentiable ℂ F ∧
      (∀ (r : ℝ) (z : Fin p → ℂ), ‖z‖ ≤ r →
        ‖F z‖ ≤ (∫ η, ‖f η‖) * Real.exp ((p : ℝ) * R * r)) ∧
      ∀ x, ‖F (realAngles x) - bandIntegral f (realAngles x)‖ ≤ k * (∫ η, g η) := by
  let s : Set (Fin p → ℝ) := Metric.closedBall 0 R
  have hi : Integrable (s.indicator f) := hf.indicator measurableSet_closedBall
  have hs : ∀ η, R < ‖η‖ → s.indicator f η = 0 := by
    intro η hη
    exact indicator_of_not_mem (by simpa [s] using hη) f
  refine ⟨band_differentiable hR hi hs, ?_, band_tail hf hk hg hg0 hfg⟩
  intro r z hz
  apply (band_growth hR hi hs hz).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply integral_mono hi.norm hf.norm
  intro η
  change ‖s.indicator f η‖ ≤ ‖f η‖
  by_cases hη : η ∈ s
  · exact le_of_eq (congrArg norm (indicator_of_mem hη f))
  · rw [indicator_of_not_mem hη, norm_zero]
    exact norm_nonneg _

end
end OnePatch.Midpoint
