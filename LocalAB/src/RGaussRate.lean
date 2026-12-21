import RGaussIntegrated

/-! Conversion from the bare estimates before attenuation to the exponential
rate and small feedback coefficient used by OrderedDecay. -/
open MeasureTheory MeasureTheory.Measure Filter Module Real Set
open scoped RealInnerProductSpace

namespace OnePatch.Packets
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
set_option maxHeartbeats 1800000

theorem cost_poly (S : Set E) (C M : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    inputCost S C M n ≤ inputCost S C M 1 * (n : ℝ)^finrank ℝ E := by
  have hh : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h₁ := one_le_pow₀ hh (n := finrank ℝ E)
  have hh' := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (√(π/C) ^ finrank ℝ E))
  unfold inputCost
  rw [← pow_mul, pow_mul', Real.sq_sqrt (by positivity), Real.sqrt_one, one_pow, one_pow,
    mul_assoc (amp _ _ _)]
  apply mul_le_mul_of_nonneg_left _ (by unfold amp; positivity)
  linarith only [hh']

def polyCost (k : ℕ) : ℝ := 4^k * k.factorial

theorem poly_rate (k n : ℕ) :
    (n : ℝ)^k * (1/16)^n ≤ polyCost k * ((1/3)^n)^2 := by
  have hp := pow_div_factorial_le_exp ((n : ℝ) * (1 / 4)) (by positivity) k
  rw [exp_nat_mul] at hp
  have hs : exp (1/4) ≤ 16/9 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have hb := hp.trans (pow_le_pow_left₀ (exp_pos _).le hs n)
  have hf := (div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp hb
  rw [mul_pow,one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hf
  have he : (16/9 : ℝ)^n * (1/16)^n = ((1/3)^n)^2 := by
    rw [← mul_pow, ← pow_mul, pow_mul' (1/3:ℝ) n 2]
    norm_num
  unfold polyCost
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ (1/16:ℝ)^n)]

theorem gaussian_rate {C A : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hc : 0 < C) (hA : 15*C ≤ A^2) :
    exp (-(A*n)^2/((n:ℝ)*C)) ≤ (1/16 : ℝ)^n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h : exp (-15) ≤ 1/16 := by
    rw [exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 15])
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le h n)
  rw [← exp_nat_mul, Real.exp_le_exp, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hA (sq_nonneg (n:ℝ))]

def rateConst (S : Set E) (C M B : ℝ) (k : ℕ) :=
  √(inputCost S C M 1 * (2*B) * polyCost (finrank ℝ E + k))

theorem rate {C M A B lo tot : ℝ} (S : Set E)
    {n : ℕ} (hn : 1 ≤ n) (hc : 0 < C) (hA : 15*C ≤ A^2) (hB : 0 ≤ B) (k : ℕ)
    (hl : lo ≤ B * (1/16)^n) (ht : tot ≤ B * (n:ℝ)^k) :
    inputCost S C M n * (lo + exp (-(A*n)^2/((n:ℝ)*C)) * tot) ≤
      (rateConst S C M B k * (1/3)^n)^2 := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hm : 0 ≤ B * (n:ℝ)^k := by positivity
  have hi := inputCost_nonneg S C M 1
  have hh : lo + exp (-(A*n)^2/((n:ℝ)*C)) * tot ≤ 2 * B * (n:ℝ)^k * (1/16)^n := by
    have hf := mul_le_mul_of_nonneg_left ht (exp_pos (-(A*n)^2/((n:ℝ)*C))).le
    have hg := mul_le_mul_of_nonneg_right (gaussian_rate hn hc hA) hm
    have hp := mul_le_mul_of_nonneg_left (one_le_pow₀ hn' (n := k))
      (by positivity : 0 ≤ B * (1/16:ℝ)^n)
    linarith only [hl,hf,hg,hp]
  refine (mul_le_mul_of_nonneg_left hh (inputCost_nonneg _ _ _ _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (cost_poly S C M hn) (by positivity)).trans ?_
  unfold rateConst
  rw [mul_pow,Real.sq_sqrt (by unfold polyCost; positivity)]
  have hp := mul_le_mul_of_nonneg_left (poly_rate (finrank ℝ E + k) n)
    (by positivity : 0 ≤ inputCost S C M 1 * (2*B))
  rw [pow_add] at hp
  linarith only [hp]

end
end OnePatch.Packets
