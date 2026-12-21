import RInverseMoment

/-! The retained inverse applied to the filtered test is an exact binomial
tail multiplier. Its size is at most one on all frequencies. -/

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

variable {Ψ : ℝ → Type*} (w : Setting Ψ) {E : Type*} [NormedAddCommGroup E]

def tailMass (d : ℝ) (z : Phase E) : ℝ :=
  (∑ j ∈ keep w d, inverseWeight w j * ((bb w z)⁻¹)^(j+8)) * spectral w z

private theorem mask_nonneg (z : Phase E) : 0 ≤ spectral w z := by
  have hb := zero_lt_one.trans_le (bb_ge w z)
  have ht := zero_lt_one.trans_le (tt_ge w z)
  change 0 ≤ (bb w z)^8 * (bb w z / tt w z)^w.N
  positivity

theorem tailMass_nonneg (d : ℝ) (z : Phase E) : 0 ≤ tailMass w d z := by
  have hb := zero_lt_one.trans_le (bb_ge w z)
  exact mul_nonneg (Finset.sum_nonneg (fun j _ =>
    mul_nonneg (inverseWeight_nonneg w j) (by positivity))) (mask_nonneg w z)

theorem tailMass_le_one (d : ℝ) (z : Phase E) : tailMass w d z ≤ 1 := by
  have hb := zero_lt_one.trans_le (bb_ge w z)
  unfold tailMass
  rw [mul_comm,← reciprocal_eq w z,reciprocal,tt,← inverse_scalar w _ _ hb.ne']
  apply mul_le_mul_of_nonneg_left _ (mask_nonneg w z)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun j _ _ => mul_nonneg (inverseWeight_nonneg w j) (by positivity))

theorem tailMass_formula (d : ℝ) (z : Phase E) :
    tailMass w d z =
      (∑ j ∈ keep w d, (gap w / bb w z)^j * w.N.choose j) * (bb w z / tt w z)^w.N := by
  have hb := zero_lt_one.trans_le (bb_ge w z)
  unfold tailMass
  change _ * ((bb w z)^8 * (bb w z / tt w z)^w.N) = _
  rw [← mul_assoc, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [inverseWeight,pow_add,mul_assoc,mul_assoc,mul_assoc,← mul_pow,
    inv_mul_cancel₀ hb.ne',one_pow,mul_one,div_eq_mul_inv,mul_pow]
  ring

private theorem choose_sum_le (d : ℝ) :
    (∑ j ∈ keep w d, (w.N.choose j : ℝ)) ≤ 2^w.N := by
  have h : (∑ j ∈ Finset.range (w.N+1), (w.N.choose j : ℝ)) = 2^w.N := by
    exact_mod_cast Nat.sum_range_choose w.N
  rw [← h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => Nat.cast_nonneg _)

open Real in
private theorem keep_exp_bound {d τ p : ℝ} (hd : 0 < d) (hτ : 0 ≤ τ)
    (hp : 0 ≤ p) (hp' : p ≤ exp (-((τ+log 2)/d))) :
    (∑ j ∈ keep w d, p^j * w.N.choose j) ≤ exp (-τ*w.N) := by
  have hc : 0 ≤ (τ+log 2)/d :=
    div_nonneg (add_nonneg hτ (log_nonneg (by norm_num))) hd.le
  have hh : ∀ j ∈ keep w d, p^j ≤ exp (-(τ+log 2)*w.N) := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    apply (pow_le_pow_left₀ hp hp' j).trans
    rw [← exp_nat_mul,exp_le_exp,mul_neg,neg_mul,neg_le_neg_iff]
    apply le_trans _ (mul_le_mul_of_nonneg_right hj' hc)
    rw [mul_comm (d * _),← mul_assoc,div_mul_cancel₀ _ hd.ne']
  calc
    _ ≤ exp (-(τ+log 2)*w.N) * (∑ j ∈ keep w d, (w.N.choose j : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right (hh j hj) (Nat.cast_nonneg _))
    _ ≤ exp (-(τ+log 2)*w.N) * 2^w.N :=
      mul_le_mul_of_nonneg_left (choose_sum_le w d) (exp_pos _).le
    _ = exp (-τ*w.N) := by
      have h : (2:ℝ)^w.N = exp (w.N * log 2) := by
        rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]
      rw [h,← exp_add]
      congr 1
      ring

/-- A radius for which every retained binomial term pays for the full binomial sum. -/
def tailRadius (A d τ : ℝ) := Real.sqrt (255 * A^2 * Real.exp ((τ+Real.log 2)/d)) + 1

theorem tailRadius_pos (A d τ : ℝ) : 0 < tailRadius A d τ := by
  unfold tailRadius
  positivity

theorem tailMass_high {d τ : ℝ} (hd : 0 < d) (hτ : 0 ≤ τ) (z : Phase E)
    (hz : |z.1| ≤ 1/4) (hη : tailRadius w.A d τ * w.N ≤ ‖z.2.2‖) :
    tailMass w d z ≤ Real.exp (-τ*w.N) := by
  have hb := zero_lt_one.trans_le (bb_ge w z)
  have ht := zero_lt_one.trans_le (tt_ge w z)
  have hu : bb w z / tt w z ≤ 1 :=
    (div_le_one ht).mpr (le_add_of_nonneg_right (gap_nonneg w))
  have hp : 0 ≤ gap w / bb w z := div_nonneg (gap_nonneg w) hb.le
  rw [tailMass_formula]
  refine (mul_le_of_le_one_right (Finset.sum_nonneg (fun _ _ => by positivity))
    (pow_le_one₀ (by positivity) hu)).trans (keep_exp_bound w hd hτ hp ?_)
  rw [div_le_iff₀ hb, Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (Real.exp_pos _)]
  let r := 255 * w.A^2 * Real.exp ((τ+Real.log 2)/d)
  have hr : 0 ≤ r := by unfold r; positivity
  have h : Real.sqrt r * w.N ≤ ‖z.2.2‖ :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _)).trans hη
  calc
    _ = (Real.sqrt r * w.N)^2 := by
      rw [mul_pow, Real.sq_sqrt hr,gap,s]
      unfold r
      ring
    _ ≤ ‖z.2.2‖^2 := pow_le_pow_left₀ (by positivity) h _
    _ ≤ ll w z := le_add_of_nonneg_left (sq_nonneg _)
    _ ≤ _ := bb_ge_ll w z hz

section Tests
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [SecondCountableTopology E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

theorem rep_inverseApprox (d : ℝ) (u : Test E) (z : Phase E) :
    rep (inverseApprox w d u) z = tailMass w d z • rep u z := by
  rw [inverseApprox,rep_finsum]
  simp_rw [rep_piece,filter_acts w u z]
  rw [← Finset.sum_smul,smul_smul]
  rfl
end Tests
end
end OnePatch.Angular.Calculus.Realization

