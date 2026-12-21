import RApprox
import RNearEnd
open Real

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

open OnePatch.Packets
set_option maxRecDepth 6500
set_option maxHeartbeats 4500000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
variable {Ψ : ℝ → Type*}
    {U : (Family E Ψ)ˣ} {P F χ D : Family E Ψ}


def price (k : ℕ) := √(polyCost (2*k))

theorem price_nonneg (k : ℕ) : 0 ≤ price k := Real.sqrt_nonneg _

theorem rate_price (k n : ℕ) :
    (n:ℝ)^k * (1/4)^n ≤ price k * (1/3)^n := by
  apply le_of_sq_le_sq _ (mul_nonneg (price_nonneg _) (by positivity))
  rw [mul_pow,mul_pow,price,Real.sq_sqrt (show 0 ≤ polyCost (2*k) by unfold polyCost; positivity),
    ← pow_mul,mul_comm k 2, ← pow_mul,pow_mul' (1/4:ℝ) n 2]
  norm_num only [show ((1:ℝ)/4)^2 = 1/16 by norm_num]
  exact poly_rate (2*k) n

theorem tail_price (n : ℕ) :
    exp (-10*(n:ℝ)) * (n:ℝ)^16 ≤ price 16 * (1/3)^n := by
  have hp : exp (-10) ≤ 1/4 := by
    rw [exp_neg,one_div]
    exact (inv_le_inv₀ (exp_pos _) (by norm_num)).mpr (by linarith [Real.add_one_le_exp 10])
  rw [mul_comm (-10:ℝ),exp_nat_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hp n)
    (by positivity)).trans (rate_price 16 n)

theorem local_price (n : ℕ) {B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) :
    n * L * (B * (1/4)^n) ≤ L * B * price 1 * (1/3)^n := by
  have h := mul_le_mul_of_nonneg_left (rate_price 1 n) (mul_nonneg hL hB)
  rw [pow_one] at h
  linarith only [h]

end
end OnePatch.Angular.Calculus.Realization
