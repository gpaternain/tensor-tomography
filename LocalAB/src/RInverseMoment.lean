import RInverseSplit
import RInverseL2

/-! Angular Sobolev cost of every retained order. The output is
uniform in the cutoff fraction and in the spectral test. -/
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


omit [FiniteDimensional ℝ E] [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] [InnerProductSpace ℝ E] in
theorem piece_moment (z : Phase E) (h : |z.1| ≤ 1/4) {m j : ℕ} (hm : m ≤ j) :
    ll w z ^ m * (inverseWeight w j * ((bb w z)⁻¹)^(j+8)) ≤
      (255^j * w.N.choose j) * (s w)^ (2*m) := by
  have hs := zero_lt_one.trans_le (s_one w)
  have h₁ : ((s w)^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (s_one w))
  have h₂ : gap w * ((s w)^2)⁻¹ = 255 := by
    rw [gap,mul_assoc,mul_inv_cancel₀ (by positivity)]
    norm_num
  have h₃ : ((s w)^2)⁻¹ ^ (j+8-m) = (s w)^ (2*m) * (((s w)^2)⁻¹)^(j+8) := by
    rw [pow_mul]
    conv_rhs => arg 2; rw [← Nat.add_sub_of_le (by omega : m ≤ j+8),pow_add]
    rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ (by positivity),one_pow,one_mul]
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (inverse_point w z h (by omega : m ≤ j+8))
    (inverseWeight_nonneg w j)).trans
  rw [h₃,pow_add]
  calc
    _ ≤ inverseWeight w j * (s w ^ (2*m) * (((s w)^2)⁻¹)^j) := by
      apply mul_le_mul_of_nonneg_left _ (inverseWeight_nonneg w j)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) h₁)
    _ = _ := by rw [inverseWeight,← h₂,mul_pow]; ring

theorem kept_binomial (d : ℝ) :
    (∑ j ∈ keep w d, (255:ℝ)^j * w.N.choose j) ≤ 256^w.N := by
  have h : ((255:ℝ)+1)^w.N =
      ∑ j ∈ Finset.range (w.N+1), (255:ℝ)^j * w.N.choose j := by
    rw [add_pow]
    simp only [one_pow,mul_one]
  norm_num at h
  rw [h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => by positivity)

def regularizer (m : ℕ) (u : Test E) := times (temp_pow (ll_temp w) m) u

theorem regularizer_eval (m : ℕ) (u : Test E) (z : Phase E) :
    rep (regularizer w m u) z = ll w z ^ m • rep u z := rep_times _ u z

theorem kept_moment (d : ℝ) (m : ℕ) (hm : ∀ j ∈ keep w d, m ≤ j) (u : Test E) :
    ‖regularizer w m (inverseApprox w d u)‖ ≤
      (256^w.N * s w ^ (2*m)) * ‖action w (filterOp E Ψ) u‖ := by
  have hs := zero_lt_one.trans_le (s_one w)
  apply rep_norm_le _ _ (by positivity)
  intro z hz
  rw [regularizer_eval,inverseApprox,rep_finsum,Finset.smul_sum]
  apply (norm_sum_le _ _).trans
  have h₁ := zero_lt_one.trans_le (ll_ge w z)
  have h₂ := zero_lt_one.trans_le (bb_ge w z)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (kept_binomial w d) (by positivity)) (norm_nonneg _))
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hj' := inverseWeight_nonneg w j
  rw [rep_piece,smul_smul,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (piece_moment w z hz (hm j hj)) (norm_nonneg _)
end
end OnePatch.Angular.Calculus.Realization
