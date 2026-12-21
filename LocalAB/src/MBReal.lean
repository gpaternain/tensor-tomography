import MBIntegral

/-! Truncation and real Lipschitz bounds for the Fourier integral. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Set OnePatch.Physical.Geometry.Contour
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

variable {p : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {f : (Fin p → ℝ) → H} {R : ℝ}

/-- A spectral tail estimate at every real evaluation point. -/
theorem band_tail {k : ℝ} {g : (Fin p → ℝ) → ℝ}
    (hf : Integrable f) (hk : 0 ≤ k) (hg : Integrable g)
    (hg0 : ∀ η, 0 ≤ g η) (hfg : ∀ η, R < ‖η‖ → ‖f η‖ ≤ k * g η)
    (x : Fin p → ℝ) :
    ‖bandIntegral ((Metric.closedBall 0 R).indicator f) (realAngles x) -
      bandIntegral f (realAngles x)‖ ≤ k * (∫ η, g η) := by
  unfold bandIntegral
  rw [← integral_sub (band_real_integrable (hf.indicator measurableSet_closedBall) x)
      (band_real_integrable hf x), ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hg.const_mul k)
  refine Eventually.of_forall fun η => ?_
  by_cases hη : η ∈ Metric.closedBall (0 : Fin p → ℝ) R
  · rw [indicator_of_mem hη, sub_self, norm_zero]
    exact mul_nonneg hk (hg0 η)
  · rw [indicator_of_not_mem hη, smul_zero, zero_sub, norm_neg, norm_smul,
      band_real_unit, one_mul]
    exact hfg η (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hη)

/-- A single integrable majorant for the first moment suffices. -/
theorem band_lip_of_majorant {g : (Fin p → ℝ) → ℝ} (hf : Integrable f)
    (hg : Integrable g) (hfg : ∀ η, ‖η‖ * ‖f η‖ ≤ g η) (x y : Fin p → ℝ) :
    ‖bandIntegral f (realAngles x) - bandIntegral f (realAngles y)‖ ≤
      (p : ℝ) * (∫ η, g η) * ‖x - y‖ := by
  unfold bandIntegral
  rw [← integral_sub (band_real_integrable hf x) (band_real_integrable hf y),
    ← integral_const_mul, ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hg.const_mul (p : ℝ)).mul_const _)
  refine Eventually.of_forall fun η => ?_
  rw [← sub_smul, norm_smul]
  apply (mul_le_mul_of_nonneg_right (bandPhase_lip (le_refl ‖η‖) x y) (norm_nonneg _)).trans
  rw [mul_right_comm, mul_assoc (p : ℝ) ‖η‖]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hfg η) (by positivity)) (norm_nonneg _)

theorem band_moment_lip (hf : Integrable f) (hm : Integrable (fun η => ‖η‖ * ‖f η‖))
    (x y : Fin p → ℝ) :
    ‖bandIntegral f (realAngles x) - bandIntegral f (realAngles y)‖ ≤
      (p : ℝ) * (∫ η, ‖η‖ * ‖f η‖) * ‖x - y‖ :=
  band_lip_of_majorant hf hm (fun _ => le_rfl) x y

theorem band_lip (_hR : 0 ≤ R) (hf : Integrable f) (hs : ∀ η, R < ‖η‖ → f η = 0)
    (x y : Fin p → ℝ) :
    ‖bandIntegral f (realAngles x) - bandIntegral f (realAngles y)‖ ≤
      (p : ℝ) * R * (∫ η, ‖f η‖) * ‖x - y‖ := by
  rw [mul_assoc (p : ℝ) R, ← integral_const_mul]
  apply band_lip_of_majorant hf (hf.norm.const_mul R) _ x y
  intro η
  by_cases hη : ‖η‖ ≤ R
  · exact mul_le_mul_of_nonneg_right hη (norm_nonneg _)
  · simp [hs η (lt_of_not_ge hη)]

end
end OnePatch.Midpoint
