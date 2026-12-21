import KRatio
import MRWeight

/-! The ratio recurrence yields a geometric bound on the whole input when
a fixed power of the slope Laplacian vanishes in each active fibre. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Real OnePatch.Packets
open scoped Topology
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500

namespace FixedOrder

private theorem exp_tail {k N : ℕ} (hk : k ≤ N) :
    Real.exp (-10 * (N : ℝ)) ≤ (1/4)^k := by
  have hp : Real.exp (-10) ≤ 1/4 := by
    rw [Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr
      (by linarith [Real.add_one_le_exp 10])
  rw [mul_comm (-10 : ℝ), Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le hp N).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)

private theorem contract {A B D : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (k : ℕ) :
    1/256 * ((A+16*B)*D*(1/4)^k) + 2*(B*D*(1/4)^k) ≤ (A+16*B)*D*(1/4)^(k+1) := by
  rw [pow_succ]
  have h : 0 ≤ D*(1/4)^k := by positivity
  linarith only [mul_nonneg ha h, mul_nonneg hb h]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
    {Ψ : ℝ → Type*} {U : (Family E Ψ)ˣ} {w : Setting Ψ}

def smallInput (w : Setting Ψ) (U : (Family E Ψ)ˣ) (z : Test E) : Prop :=
  ‖action w (U.val : Family E Ψ) z‖ ≤ exp (-10*w.N)*‖z‖

private theorem decay_aux (h : Separator U w) (z : Test E)
    (hr : ‖action w (U.val : Family E Ψ) z‖ ≤ exp (-10*w.N)*‖z‖)
    {D : ℝ} (hd : ‖z‖ ≤ D) (k : ℕ) (hk : k ≤ w.N) :
    ‖action w (U.val : Family E Ψ) (action w ((ratioOp E Ψ)^k) z)‖ ≤ D * (1/4)^k := by
  apply (h.iterates k z).trans
  apply hr.trans
  rw [mul_comm D]
  exact mul_le_mul (exp_tail hk) hd (norm_nonneg z) (by positivity)

def smallAt (w : Setting Ψ) (U : (Family E Ψ)ˣ) (v : Test E) : Prop :=
  smallInput w U (action w ((baseB E Ψ)^8) v)

private theorem initial_decay (h : Separator U w) (v : Test E)
    (hr : smallAt w U v) (k : ℕ) (hk : k ≤ w.N) :
    ‖action w (U.val : Family E Ψ) (iterateRatio w v k)‖ ≤
      upper w.A v * (w.N:ℝ)^16 * (1/4)^k := by
  rw [iterateRatio,upper,mul_comm _ ((w.N:ℝ)^16)]
  have hb := B_eighth w v
  unfold smallAt at hr
  generalize action w ((baseB E Ψ)^8) v = z at hr hb ⊢
  unfold smallInput at hr
  exact decay_aux h z hr hb k hk

theorem iterate_bound (h : Separator U w) (v : Test E) (p : ℕ)
    (hU : ∀ y, ‖action w (U.val : Family E Ψ) y‖ ≤ ‖y‖)
    (hr : smallAt w U ((step w)^[p] v))
    (k : ℕ) (hk : k ≤ w.N) :
    ‖action w (U.val : Family E Ψ) (iterateRatio w v k)‖ ≤
      cost w p v * (w.N:ℝ)^16 * (1/4)^k := by
  induction p generalizing v k with
  | zero =>
    rw [cost]
    rw [Function.iterate_zero_apply] at hr
    exact initial_decay (U := U) (w := w) h v hr k hk
  | succ p ih =>
    rw [Function.iterate_succ_apply (step w) p v] at hr
    have lower (j : ℕ) (hj : j ≤ w.N) := ih (v := step w v) (k := j) hr hj
    induction k with
    | zero =>
      rw [pow_zero,mul_one,cost]
      exact (h.initial_bound v hU 0).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) (cost_nonneg _ _ _))) (by positivity))
    | succ k prev =>
      have hk' := Nat.le_of_succ_le hk
      refine (one_step h v k).trans ((add_le_add
        (mul_le_mul_of_nonneg_left (prev hk') (by norm_num : (0:ℝ) ≤ 1/256))
        (mul_le_mul_of_nonneg_left (lower k hk') (by norm_num : (0:ℝ) ≤ 2))).trans ?_)
      rw [cost]
      exact contract (by unfold upper; positivity) (cost_nonneg _ _ _) (by positivity) k

theorem of_vanishing (h : Separator U w) (v : Test E) (p : ℕ)
    {φ : ℝ × E → E → ℝ} (weight : Multiplies w U φ) (hs : ∀ y q, φ y q ≤ 0)
    (hz : ∀ y q, φ y q ≠ -10 → ∀ᶠ z in 𝓝 q, physical (action w ((qLap E Ψ)^p) v) y z = 0) :
    ‖weighted U w v‖ ≤ cost w p v * price 16 * (1/3)^w.N ∧
    w.N * ‖weighted U w v‖ ≤ cost w p v * price 17 * (1/3)^w.N := by
  have hr : smallAt w U ((step w)^[p] v) := by
    unfold smallAt smallInput
    apply weight.off
    intro y q hn
    apply baseB_pow_local_zero
    filter_upwards [hz y q hn] with z he
    rw [many_steps,act_pair,physical_exp_pow,he,mul_zero]
  have ht := iterate_bound h v p (weight.contract hs) hr w.N le_rfl
  rw [iterate_weight] at ht
  have hc := cost_nonneg w p v
  constructor
  · refine ht.trans ?_
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (rate_price 16 w.N) hc
  · apply (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg w.N)).trans
    have he : (w.N:ℝ) * (cost w p v * (w.N:ℝ)^16 * (1/4)^w.N) =
        cost w p v * ((w.N:ℝ)^17 * (1/4)^w.N) := by ring
    rw [he,mul_assoc (cost w p v) (price 17)]
    exact mul_le_mul_of_nonneg_left (rate_price 17 w.N) hc

end FixedOrder
end
end OnePatch.Angular.Calculus.Realization
