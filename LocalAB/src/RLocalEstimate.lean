import RLocalPower
import RLocalBinomial
import RLocalPrice

/-! Uniform local estimate with explicit prefactor, for all admissible Settings. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 180000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*} (w : Setting Ψ)

theorem exp_power_cost (u : Test E) (j : ℕ) :
    ‖action w ((expOp E Ψ)^j) u‖ ≤ (2:ℝ)^j * ‖u‖ := by
  apply (exp_acts.pow j).multiplier_norm w u (by positivity)
  intro z hz
  rw [timeFactor_eq hz,abs_of_nonneg (by positivity)]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  have hb := mul_self_le_mul_self (abs_nonneg _) hz
  rw [← sq, sq_abs] at hb
  refine (Real.exp_bound_div_one_sub_of_interval (sq_nonneg z.1) (by linarith)).trans ?_
  apply (div_le_iff₀ (by linarith)).mpr
  linarith

variable {w} {u : Test E} {K C : ℝ}

theorem LaplacianBounds.piece (h : LaplacianBounds w u K C) (n j : ℕ)
    (hj : j ≤ w.N+8) :
    ‖binomialPiece w u n j‖ ≤
      K * ((2*C*(w.N:ℝ)^2)^j * (s w ^ 2)^(n-j) * n.choose j) := by
  rw [binomialPiece,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((exp_power_cost w _ j).trans
    (mul_le_mul_of_nonneg_left (h.powers j hj) (by positivity))) (by positivity)).trans_eq ?_
  simp only [mul_pow]
  ring

theorem LaplacianBounds.binomial (h : LaplacianBounds w u K C) (n : ℕ)
    (hn : n ≤ w.N+8) :
    ‖action w ((baseB E Ψ)^n) u‖ ≤ K * (s w ^ 2 + 2*C*(w.N:ℝ)^2)^n := by
  rw [B_binomial,add_comm (s w^2),add_pow,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j hj => ?_))
  exact h.piece n j (le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hn)

theorem LaplacianBounds.B_power (h : LaplacianBounds w u K C) (hA : 2*C ≤ w.A^2) :
    ‖action w ((baseB E Ψ)^(w.N+8)) u‖ ≤ K * (2*s w^2)^(w.N+8) := by
  refine (h.binomial _ le_rfl).trans (mul_le_mul_of_nonneg_left ?_ h.pref)
  have hc := h.cost
  apply pow_le_pow_left₀ (by positivity)
  rw [s,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right hA (sq_nonneg (w.N:ℝ))]

theorem LaplacianBounds.filter_local (h : LaplacianBounds w u K C)
    (hA : 2*C ≤ w.A^2) :
    ‖action w (filterOp E Ψ) u‖ ≤ K * localPrice w.A * (1/4)^w.N := by
  rw [filter_factorization]
  refine (Tinv_power_cost w _ _).trans
    ((mul_le_mul_of_nonneg_left (h.B_power hA) (by positivity)).trans ?_)
  rw [mul_left_comm, mul_assoc K (localPrice w.A)]
  exact mul_le_mul_of_nonneg_left
    (local_absorb (D := 16) (by norm_num)
      (lt_of_lt_of_le (by norm_num) w.large) w.count) h.pref

end
end OnePatch.Angular.Calculus.Realization
