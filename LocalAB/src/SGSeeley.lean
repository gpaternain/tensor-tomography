import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A dyadic Seeley sequence constructed from one recursion. The first
difference of the moments is a multiple of a series vanishing at the
nontrivial dyadic nodes. Absolute convergence follows from a ratio bound. -/
namespace OnePatch.Physical.Geometry.Contour
open Filter Function Set Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6400

namespace Seeley

def b : ℕ → ℝ
  | 0 => 1
  | i+1 => -b i / (2^(i+1)-1)

def w (i : ℕ) := -((2:ℝ)^i)
def a (i : ℕ) := b i * ((2:ℝ)^i / (1 + 2^i))

private theorem den (i : ℕ) : 0 < (2:ℝ)^(i+1)-1 :=
  sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero i))

private theorem norm_b (i : ℕ) : ‖b (i+1)‖ = ‖b i‖ / ((2:ℝ)^(i+1)-1) := by
  rw [b,norm_div,norm_neg,Real.norm_eq_abs ((2:ℝ)^(i+1)-1),abs_of_pos (den i)]

private theorem norm_a (i : ℕ) : ‖a i‖ ≤ ‖b i‖ := by
  have h : 0 ≤ (2:ℝ)^i / (1+2^i) := by positivity
  rw [a,norm_mul,Real.norm_eq_abs (_ / _),abs_of_nonneg h]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)

private theorem w_succ (i : ℕ) : w (i+1) = 2 * w i := by
  rw [w,w,pow_succ',mul_neg]

theorem summable_b (k : ℕ) : Summable (fun i => b i * w i ^ k) := by
  apply summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num)
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually (eventually_ge_atTop (2*(2:ℝ)^k + 1))] with i hi
  have hb : 2*(2:ℝ)^k ≤ 2^(i+1) - 1 := by
    rw [pow_succ]
    linarith [show (0:ℝ) ≤ 2^i by positivity]
  have he : (2:ℝ)^k / (2^(i+1) - 1) ≤ 1/2 := by
    rw [div_le_iff₀ (den i)]
    linarith
  rw [w_succ,mul_pow,norm_mul,norm_mul,norm_b,norm_mul,Real.norm_eq_abs ((2:ℝ)^k),
    abs_of_nonneg (by positivity)]
  convert mul_le_mul_of_nonneg_right he (mul_nonneg (norm_nonneg (b i))
    (norm_nonneg (w i ^ k))) using 1
  ring

theorem summable_a (k : ℕ) : Summable (fun i => a i * w i ^ k) := by
  refine Summable.of_norm_bounded _ (summable_b k).norm fun i => ?_
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_a i) (norm_nonneg _)

private theorem moment_step (k : ℕ) :
    (∑' i, b i * w i ^ (k+1)) + ∑' i, b i * w i ^ k =
    2^k * ∑' i, b i * w i ^ k := by
  let f := fun i => b i * w i ^ (k+1) + b i * w i ^ k
  have hs : Summable f := (summable_b (k+1)).add (summable_b k)
  have h₀ : f 0 = 0 := by simp [f,w,pow_succ]
  rw [← (summable_b (k+1)).tsum_add (summable_b k)]
  change (∑' i, f i) = _
  rw [hs.tsum_eq_zero_add,h₀,zero_add,← tsum_mul_left]
  apply tsum_congr
  intro i
  change b (i+1) * w (i+1) ^ (k+1) + b (i+1) * w (i+1) ^ k = _
  rw [pow_succ (w (i+1)),w_succ,mul_pow,b]
  have hd := (den i).ne'
  field_simp
  simp only [w,pow_succ (2:ℝ) i]
  ring

theorem vanish (k : ℕ) : ∑' i, b i * w i ^ (k+1) = 0 := by
  induction k with
  | zero => simpa only [pow_zero,one_mul,add_eq_right] using moment_step 0
  | succ k ih => simpa only [ih,add_zero,mul_zero] using moment_step (k+1)

theorem moment (k : ℕ) : ∑' i, a i * w i ^ k = ∑' i, a i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih]
    apply sub_eq_zero.mp
    rw [← (summable_a (k+1)).tsum_sub (summable_a k),← vanish k]
    apply tsum_congr
    intro i
    rw [pow_succ,a,w]
    field_simp
    ring

private theorem tail (i : ℕ) : ‖a (i+3)‖ ≤ ((1:ℝ)/2)^i * (1/21) := by
  have h : ‖b (i+3)‖ ≤ ((1:ℝ)/2)^i * ‖b (0+3)‖ := by
    apply le_geom (u := fun n => ‖b (n+3)‖) (by norm_num)
    intro k _
    change ‖b ((k+3)+1)‖ ≤ _
    rw [norm_b,div_le_iff₀ (den _)]
    have hp : (2:ℝ)^2 ≤ 2^(k+3+1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hq : (1:ℝ) ≤ (1/2) * (2^(k+3+1)-1) := by linarith
    rw [mul_comm (1/2:ℝ),mul_assoc]
    exact le_mul_of_one_le_right (norm_nonneg _) hq
  have hb : ‖b (0+3)‖ = 1/21 := by norm_num [b,Real.norm_eq_abs]
  rw [hb] at h
  exact (norm_a (i+3)).trans h

theorem positive : 0 < ∑' i, a i := by
  have ha : Summable a := by simpa using summable_a 0
  have h : ‖∑' i, a (i+3)‖ ≤ 2 * (1/21) := by
    have h' := hasSum_geometric_two.mul_right ((1:ℝ)/21)
    refine (norm_tsum_le_tsum_norm ((summable_nat_add_iff 3).mpr ha).norm).trans ?_
    rw [← h'.tsum_eq]
    exact ((summable_nat_add_iff 3).mpr ha).norm.tsum_le_tsum tail h'.summable
  rw [Real.norm_eq_abs] at h
  have hf : ∑ i ∈ Finset.range 3, a i = 1/10 := by norm_num [Finset.sum_range_succ,a,b]
  rw [← ha.sum_add_tsum_nat_add 3,hf]
  linarith [(abs_le.mp h).1]

end Seeley

/-- Signed reflection weights simultaneously reproduce all jets at zero.
For real series `HasSum` also gives absolute summability. -/
theorem seeley_sequence :
    ∃ a : ℕ → ℝ, ∀ k : ℕ, HasSum (fun i => a i * (-(2:ℝ)^i)^k) 1 := by
  let s := ∑' i, Seeley.a i
  have hs : s ≠ 0 := Seeley.positive.ne'
  refine ⟨fun i => s⁻¹ * Seeley.a i,fun k => ?_⟩
  have h := (Seeley.summable_a k).hasSum.mul_left s⁻¹
  rw [Seeley.moment k,inv_mul_cancel₀ hs] at h
  exact h.congr_fun fun i => mul_assoc _ _ _

end
end OnePatch.Physical.Geometry.Contour
