import RInverseExact

/-! Uniform multiplier norms and the exact factorization used on a cutoff test. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 180000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*} (w : Setting Ψ)

theorem Acts.multiplier_norm {P : Family E Ψ} {a : Setting Ψ → Phase E → ℝ}
    (h : Acts P a) (u : Test E) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ z, |z.1| ≤ 1/4 → |a w z| ≤ C) :
    ‖action w P u‖ ≤ C * ‖u‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,norm_squared,norm_squared,← integral_const_mul]
  apply integral_mono (norm_integrable _) ((norm_integrable _).const_mul _)
  intro z
  dsimp only
  rw [h w u z]
  by_cases hz : |z.1| ≤ 1/4
  · rw [norm_smul,mul_pow,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hb z hz) 2) (sq_nonneg _)
  · rw [rep_zero _ z (le_of_not_ge hz),smul_zero,norm_zero]
    simp

theorem Tinv_power_cost (u : Test E) (n : ℕ) :
    ‖action w ((Tinv E Ψ)^n) u‖ ≤ (((16 * s w)^2)⁻¹)^n * ‖u‖ := by
  apply (T_inv_acts.pow n).multiplier_norm w u (by positivity)
  intro z _
  have hs := zero_lt_one.trans_le (s_one w)
  have ht : (16 * s w)^2 ≤ tt w z := by
    unfold tt bb gap
    linarith only [mul_nonneg (timeFactor_nonneg z.1) (sq_nonneg ‖z.2.2‖)]
  have ht' := zero_lt_one.trans_le (tt_ge w z)
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) ht) n

theorem filter_factorization (u : Test E) :
    action w (filterOp E Ψ) u =
      action w ((Tinv E Ψ)^w.N) (action w ((baseB E Ψ)^(w.N+8)) u) := by
  apply test_ext
  intro z
  rw [filter_acts w u z,(T_inv_acts.pow w.N) w _ z,
    (B_acts.pow (w.N+8)) w u z,smul_smul]
  change ((bb w z)^8 * (bb w z / tt w z)^w.N) • rep u z = _
  congr 1
  dsimp only
  rw [div_eq_mul_inv,mul_pow,pow_add]
  ring

end
end OnePatch.Angular.Calculus.Realization
