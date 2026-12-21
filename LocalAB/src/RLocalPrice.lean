import RTotal

/-! Polynomial absorption for the near part of the slope cutoff. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 180000

open Real

theorem local_polynomial_loss (N k : ℕ) :
    (N : ℝ) ^ k ≤ (2 : ℝ) ^ k * (Nat.factorial k : ℝ) * 2 ^ N := by
  have he : exp (1/2) ≤ 2 := by
    refine (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans ?_
    norm_num
  have hp := pow_div_factorial_le_exp ((N : ℝ) * (1 / 2)) (by positivity) k
  rw [exp_nat_mul] at hp
  have hb := hp.trans (pow_le_pow_left₀ (exp_pos _).le he N)
  have hf : 0 < (Nat.factorial k : ℝ) := by positivity
  have h := (div_le_iff₀ hf).mp hb
  convert mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ)^k by positivity) using 1
  · rw [← mul_pow,show (2:ℝ) * (N * (1/2)) = N by ring]
  · ring

def localPrice (A : ℝ) := (2 : ℝ)^8 * (2 * A)^16 * (Nat.factorial 16 : ℝ)

theorem local_absorb {D A : ℝ} {N : ℕ} (hD : 8 ≤ D) (hA : 0 < A) (hN : 0 < N) :
    let s := A * (N:ℝ)
    (((D * s)^2)⁻¹)^N * (2 * s^2)^(N+8) ≤ localPrice A * (1/4)^N := by
  intro s
  have hs : 0 < s := by unfold s; positivity
  have hd : 0 < D := by linarith
  have hr : ((D * s)^2)⁻¹ * (2 * s^2) ≤ (1:ℝ)/8 := by
    apply (inv_mul_le_iff₀ (by positivity)).mpr
    have hsq : 64 ≤ D ^ 2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg s),sq_nonneg s]
  rw [pow_add,← mul_assoc,← mul_pow,mul_comm]
  calc
    _ ≤ (2 * s^2)^8 * ((1:ℝ)/8)^N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr N) (by positivity)
    _ = 2 ^ 8 * A ^ 16 * (N:ℝ)^16 * ((1:ℝ)/8)^N := by unfold s; ring
    _ ≤ 2 ^ 8 * A ^ 16 * (2 ^ 16 * (Nat.factorial 16 : ℝ) * 2 ^ N) *
          ((1:ℝ)/8)^N :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (local_polynomial_loss N 16) (by positivity)) (by positivity)
    _ = _ := by
      rw [localPrice,show ((1 : ℝ) / 4) = 2 * (1 / 8) by norm_num, mul_pow _ _ N]
      ring

end
end OnePatch.Angular.Calculus.Realization
