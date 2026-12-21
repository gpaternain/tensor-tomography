import FRate

/-! Exponential decay for a two-step recurrence with a fixed forcing term. -/
namespace OnePatch.Angular.Calculus.Realization
noncomputable section
set_option maxHeartbeats 1600000

private theorem ratio_tail (n : ℕ) :
    Real.exp (-10 * (n : ℝ)) ≤ (1/4)^n := by
  have hp : Real.exp (-10) ≤ 1/4 := by
    rw [Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr
      (by linarith [Real.add_one_le_exp 10])
  rw [mul_comm (-10 : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hp n

theorem ratio_recurrence {n : ℕ} (b : ℕ → ℝ) {B D : ℝ}
    (hb : 0 ≤ B) (hd : 0 ≤ D) (b₀ : b 0 ≤ B) (b₁ : b 1 ≤ B)
    (rec : ∀ k, b (k+2) ≤ (1/64)*(b (k+1) + b k) + 4*D*Real.exp (-10*n)) :
    b n ≤ (4*B+128*D)*(1/4)^n := by
  suffices h : ∀ j : ℕ, j ≤ n → b j ≤ (4*B+128*D)*(1/4)^j from h n le_rfl
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    match j with
    | 0 => rw [pow_zero]; linarith
    | 1 => rw [pow_one]; linarith
    | k+2 =>
      have h₀ := ih k (by omega) (by omega)
      have h₁ := ih (k+1) (by omega) (by omega)
      have he : Real.exp (-10*n) ≤ (1/4 : ℝ)^k :=
        (ratio_tail n).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      refine (rec k).trans ((add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add h₁ h₀) (by norm_num : (0:ℝ) ≤ 1/64))
        (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*D))).trans ?_)
      rw [pow_succ, pow_add]
      have hp : 0 ≤ (1/4 : ℝ)^k := by positivity
      linarith only [mul_nonneg hb hp,mul_nonneg hd hp]

theorem ratio_rate {n : ℕ} (b : ℕ → ℝ) {B D : ℝ}
    (hb : 0 ≤ B) (hd : 0 ≤ D)
    (b₀ : b 0 ≤ B*(n:ℝ)^16) (b₁ : b 1 ≤ B*(n:ℝ)^16)
    (rec : ∀ k, b (k+2) ≤ (1/64)*(b (k+1) + b k) +
      4*(D*(n:ℝ)^16)*Real.exp (-10*n)) :
    b n ≤ (4*B+128*D) * price 16 * (1/3)^n ∧
    n * b n ≤ (4*B+128*D) * price 17 * (1/3)^n := by
  have hc : 0 ≤ 4*B+128*D := by positivity
  have h := ratio_recurrence (n := n) b
    (mul_nonneg hb (by positivity : 0 ≤ (n:ℝ)^16))
    (mul_nonneg hd (by positivity : 0 ≤ (n:ℝ)^16)) b₀ b₁ rec
  constructor
  · exact h.trans ((show (4*(B*(n:ℝ)^16)+128*(D*(n:ℝ)^16))*(1/4)^n =
        (4*B+128*D)*((n:ℝ)^16*(1/4)^n) by ring).trans_le
      ((mul_le_mul_of_nonneg_left (rate_price 16 n) hc).trans_eq (mul_assoc ..).symm))
  · apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans
    rw [mul_assoc (4*B+128*D)]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (rate_price 17 n) hc)

end
end OnePatch.Angular.Calculus.Realization
