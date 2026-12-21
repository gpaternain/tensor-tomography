import FourierMoments
import Mathlib.Analysis.Distribution.SchwartzSpace

/-! Every Schwartz input in frequency satisfies the weighted L²
hypothesis for every fixed pair of real indices. -/
namespace OnePatch.Angular
open Real MeasureTheory
open scoped SchwartzMap
noncomputable section
set_option maxHeartbeats 1200000

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem weighted_schwartz_integrable (N : ℕ) (b j : ℝ) {s t κ : ℝ}
    (hs : 1 ≤ s) (ht : |t| ≤ 1/4) (hk : 0 ≤ κ) (v : 𝓢(E,H)) :
    Integrable (fun x => ‖slopeWeight N κ s t b j x • v x‖ ^ 2) := by
  let K := fun x => (‖v x‖ : ℂ)
  have he (x : E) : ‖K x‖ = ‖v x‖ := by simp [K]
  let D := SchwartzMap.seminorm ℝ 0 0 v
  let m := momentOrder E (2*b) (2*j)
  let P := SchwartzMap.seminorm ℝ m 0 v
  have hD (x : E) : ‖v x‖ ≤ D := v.norm_le_seminorm ℝ x
  have h₀ (x : E) : ‖K x‖ ≤ max D P := by
    rw [he]
    exact (hD x).trans (le_max_left _ _)
  have h₁ (x : E) : ‖x‖ ^ m * ‖K x‖ ≤ max D P := by
    rw [he]
    exact (v.norm_pow_mul_le_seminorm ℝ m x).trans (le_max_right _ _)
  have hc : Continuous K := Complex.continuous_ofReal.comp v.continuous.norm
  have hi := (kernel_moment (2*b) (2*j) hc h₀ h₁).1
  let w : E → ℝ := slopeWeight N κ s t b j
  let L := (2 * exp (1/16)) ^ |b| * w 0
  have hw : Continuous w := slopeWeight_continuous N b j hs hk
  have hp (x : E) : 0 < w x := slopeWeight_pos N b j hs hk x
  apply (hi.const_mul (L ^ 2 * D)).mono' ((hw.smul v.continuous).norm.pow 2).aestronglyMeasurable
  filter_upwards with x
  change ‖‖w x • v x‖ ^ 2‖ ≤ L ^ 2 * D * momentKernel (2*b) (2*j) K x
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_of_nonneg (hp x).le]
  have hr : w x ≤ L * (1 + ‖x‖) ^ (2 * |b| + |j|) := by
    have h := slopeWeight_ratio hs ht hk N b j x (0 : E)
    rw [sub_zero, div_le_iff₀ (hp 0), mul_right_comm] at h
    exact h
  have hpow : (1 + ‖x‖) ^ (2 * |2*b| + |2*j|) =
      ((1 + ‖x‖) ^ (2 * |b| + |j|)) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (zero_lt_two : (0:ℝ) < 2), ← Real.rpow_two,
      ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  unfold momentKernel
  rw [he, hpow, mul_pow]
  calc
    _ ≤ (L * (1 + ‖x‖) ^ (2 * |b| + |j|)) ^ 2 * (D * ‖v x‖) := by
      apply mul_le_mul (pow_le_pow_left₀ (hp x).le hr _) _ (sq_nonneg _) (sq_nonneg _)
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hD x) (norm_nonneg _)
    _ = _ := by ring

end
end OnePatch.Angular
