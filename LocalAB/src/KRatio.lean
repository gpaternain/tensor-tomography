import MRDecay
import MDBase

/-! A first order recurrence for the ratio multiplier. Iterating in the
number of Laplacians keeps the coefficient 1/256 independent of the
polynomial degree. The constants may depend on that degree. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Real OnePatch.Packets
open scoped Topology
noncomputable section
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
    {Ψ : ℝ → Type*} {U : (Family E Ψ)ˣ} (w : Setting Ψ)

namespace FixedOrder

/-- One step of differentiation is multiplication by a(t) times the
positive slope Laplacian. It is independent of the large parameter. -/
def step (v : Test E) : Test E := action w (expOp E Ψ * qLap E Ψ) v

theorem step_eq (w' : Setting Ψ) (v : Test E) : step w v = step w' v := by
  unfold step
  apply test_ext
  intro z
  rw [(exp_acts.mul qLap_acts) w v z,(exp_acts.mul qLap_acts) w' v z]

theorem many_steps (v : Test E) (p : ℕ) :
    (step w)^[p] v = action w ((expOp E Ψ)^p * (qLap E Ψ)^p) v := by
  apply test_ext
  intro z
  rw [((exp_acts.pow p).mul (qLap_acts.pow p)) w v z]
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ_apply',step,(exp_acts.mul qLap_acts) w _ z,ih,smul_smul]
    congr 1
    ring

/-- The norm of every derivative used in the recursion is fixed before N. -/
def cost : ℕ → Test E → ℝ
  | 0, v => upper w.A v
  | p+1, v => upper w.A v + 16 * cost p (step w v)

theorem cost_nonneg (p : ℕ) (v : Test E) : 0 ≤ cost w p v := by
  induction p generalizing v with
  | zero => exact norm_nonneg _
  | succ p ih =>
    rw [cost]
    exact add_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (ih _))

theorem cost_eq (w' : Setting Ψ) (ha : w.A = w'.A) (p : ℕ) (v : Test E) :
    cost w p v = cost w' p v := by
  induction p generalizing v with
  | zero => rw [cost,cost,ha]
  | succ p ih => rw [cost,cost,ha,step_eq w w',ih]

private theorem rep_iter (v : Test E) (k : ℕ) (z : Phase E) :
    rep (iterateRatio w v k) z = ((bb w z / tt w z)^k * bb w z^8) • rep v z := by
  rw [iterateRatio,(ratio_acts.pow k) w _ z,(B_acts.pow 8) w v z,smul_smul]

private theorem scalar (r b c a l : ℝ) (k : ℕ)
    (h : r - 1/256 = (1-r)*c*(a*l)) :
    r^(k+1) * b^8 = (1/256) * (r^k * b^8) +
      c * ((1-r) * ((r^k * b^8) * (a*l))) := by
  rw [show c * ((1-r) * ((r^k * b^8) * (a*l))) =
    ((1-r)*c*(a*l)) * (r^k*b^8) by ring, ← h]
  ring

theorem identity (v : Test E) (k : ℕ) :
    iterateRatio w v (k+1) = ((1:ℝ)/256) • iterateRatio w v k +
      (256*s w^2)⁻¹ • action w (1-ratioOp E Ψ) (iterateRatio w (step w v) k) := by
  apply test_ext
  intro z
  rw [map_add,SchwartzMap.add_apply,map_smul,SchwartzMap.smul_apply,
    map_smul,SchwartzMap.smul_apply,rep_iter,rep_iter,(Acts.one.sub ratio_acts) w _ z,
    rep_iter,step,(exp_acts.mul qLap_acts) w v z]
  simp only [smul_smul,← add_smul]
  exact congrArg (fun c : ℝ => c • rep v z) (scalar _ _ _ _ _ k (ratio_shift w z))

variable {w}

theorem one_step (h : Separator U w) (v : Test E) (k : ℕ) :
    ‖action w (U.val : Family E Ψ) (iterateRatio w v (k+1))‖ ≤
      (1/256) * ‖action w (U.val : Family E Ψ) (iterateRatio w v k)‖ +
      2 * ‖action w (U.val : Family E Ψ) (iterateRatio w (step w v) k)‖ := by
  rw [identity,map_add,action_smul_real,action_smul_real]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/256)]
  · have hc : 1 ≤ 256*s w^2 :=
      (one_le_pow₀ (s_one w)).trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hc))]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hc)).trans (h.complement _)

end FixedOrder
end
end OnePatch.Angular.Calculus.Realization
