import ExteriorUnique
import Mathlib.Analysis.Complex.LocallyUniformLimit

namespace OnePatch.Physical.Geometry.Contour
open Laurent Laurent.Circle Set Filter Topology
open scoped BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1800000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The real tail determines the entire circle. -/
theorem tail_boundary {T R : ℝ} (hr : 0 < R) (ht : R < T)
    {P : FormalMultilinearSeries ℝ (ℝ × V) ℂ} {F : ℝ × V → ℂ} {H : ℂ → ℂ}
    (b : V) (hf : HasFPowerSeriesAt F P 0)
    (hb : R⁻¹ • ((1,b) : ℝ × V) ∈ EMetric.ball 0 P.radius)
    (hT : T⁻¹ • ((1,b) : ℝ × V) ∈ EMetric.ball 0 P.radius)
    (ha : ∀ z, T ≤ ‖z‖ → AnalyticAt ℂ H z)
    (he : ∀ᶠ t : ℝ in atTop, H t = Laurent.extend 2 F t (1,b)) (θ : ℝ) :
    boundary (hr.trans ht) 2 P b θ = H (point T θ) := by
  let u : ℝ × V := (1,b)
  let S (n : ℕ) (z : ℂ) := z⁻¹ ^ n * term P n u
  let A (z : ℂ) := z * ∑' n, S n z
  let D := {z : ℂ | R < ‖z‖}
  have hop : IsOpen D := isOpen_lt continuous_const continuous_norm
  have hd : DifferentiableOn ℂ (fun z => ∑' n, S n z) D := by
    refine Complex.differentiableOn_tsum_of_summable_norm (P.summable_norm_apply hb)
      ?_ hop ?_
    · intro n z hz
      have hn : z ≠ 0 := norm_pos_iff.mp (hr.trans hz)
      exact (((differentiableAt_id.inv hn).pow n).mul_const _).differentiableWithinAt
    intro n z hz
    change ‖z⁻¹ ^ n * term P n u‖ ≤ ‖term P n (R⁻¹ • u)‖
    rw [term_smul, norm_smul, norm_mul, norm_pow, norm_inv, norm_pow, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (inv_anti₀ hr (show R ≤ ‖z‖ from le_of_lt hz)) _) (norm_nonneg _)
  have han (z : ℂ) (hz : T ≤ ‖z‖) : AnalyticAt ℂ A z :=
    analyticAt_id.mul (hd.analyticOnNhd hop z (lt_of_lt_of_le ht hz))
  have hl : Tendsto (fun t : ℝ => t⁻¹ • u) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul (tendsto_const_nhds (x := u))
  have htay : ∀ᶠ t : ℝ in atTop, A t = H t := by
    filter_upwards [he,hl.eventually hf.eventually_hasSum] with t h hh
    rw [h]
    have hs : HasSum (fun n => S n t) (F (t⁻¹ • u)) := by
      rw [zero_add] at hh
      apply hh.congr_fun
      intro n
      change _ = term P n (t⁻¹ • u)
      rw [term_smul]
      simp [S,Complex.real_smul]
    simp [A,hs.tsum_eq,Laurent.extend,Complex.real_smul,u]
  rw [← exterior_unique han ha htay _ (point_norm (hr.trans ht) θ).ge]
  have h₂ := (BoundedContinuousFunction.evalCLM ℂ θ).hasSum (expansion (hr.trans ht) 2 P b hT)
  change (BoundedContinuousFunction.evalCLM ℂ θ) (boundary (hr.trans ht) 2 P b) = _
  unfold A
  rw [← h₂.tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro n
  change mono (hr.trans ht) ((2 : ℤ)-1-n) (term P n u) θ = _
  rw [mono_apply,zpow_sub₀ (point_ne (hr.trans ht) θ) ((2 : ℤ)-1) n,zpow_natCast]
  norm_num [S, div_eq_mul_inv, inv_pow, mul_assoc]

end
end OnePatch.Physical.Geometry.Contour
