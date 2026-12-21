import RInverseExact

/-! Uniform L² gain of all powers of the concrete inverse. The
time coefficient is only needed on the open slab. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 185000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*} (w : Setting Ψ)


theorem rep_norm_le (f g : Test E) {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ z : Phase E, |z.1| ≤ 1/4 → ‖rep f z‖ ≤ C * ‖rep g z‖) :
    ‖f‖ ≤ C * ‖g‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,norm_squared,norm_squared,← integral_const_mul]
  apply integral_mono (norm_integrable f) ((norm_integrable g).const_mul _)
  intro z
  dsimp only
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rcases le_total |z.1| (1/4) with h | h
  · exact he z h
  · rw [rep_zero f z h,norm_zero]
    positivity

omit [FiniteDimensional ℝ E] [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] [InnerProductSpace ℝ E] in
theorem bb_ge_ll (z : Phase E) (h : |z.1| ≤ 1/4) :
    ll w z ≤ bb w z := by
  rw [bb,ll,timeFactor_eq h]
  exact add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp (sq_nonneg _)))

omit [FiniteDimensional ℝ E] [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] [InnerProductSpace ℝ E] in
theorem inverse_point (z : Phase E) (h : |z.1| ≤ 1/4)
    {k m : ℕ} (hm : m ≤ k) :
    ll w z ^ m * ((bb w z)⁻¹)^k ≤ ((s w ^ 2)⁻¹)^(k-m) := by
  have hs := zero_lt_one.trans_le (s_one w)
  have hb := zero_lt_one.trans_le (bb_ge w z)
  have hl := zero_lt_one.trans_le (ll_ge w z)
  have h₁ : (bb w z)⁻¹ ≤ (s w ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) ((le_add_of_nonneg_right (sq_nonneg _)).trans (bb_ge_ll w z h))
  have h₂ : ll w z * (bb w z)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one hb]
    exact bb_ge_ll w z h
  conv_lhs => arg 2; rw [← Nat.add_sub_of_le hm,pow_add]
  rw [← mul_assoc,← mul_pow]
  apply (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) h₂)).trans
  exact pow_le_pow_left₀ (by positivity) h₁ _

theorem inverse_L2 (k : ℕ) (v : Test E) :
    ‖action w ((Binv E Ψ)^k) v‖ ≤ ((s w ^ 2)⁻¹)^k * ‖v‖ := by
  apply rep_norm_le _ _ (by positivity)
  intro z hz
  have hb := zero_lt_one.trans_le (bb_ge w z)
  rw [Binv_pow_acts _ w _ _,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (by simpa using inverse_point w z hz (Nat.zero_le k))
    (norm_nonneg _)
end
end OnePatch.Angular.Calculus.Realization
