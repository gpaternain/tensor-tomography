import MRContract
import MRIdentity
import MRRate

/-! Exponential suppression of polynomial data from a fixed bilaplacian.
All estimates hold on the original, uncut test. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Real OnePatch.Packets
open scoped Topology
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6500
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
variable {Ψ : ℝ → Type*} {C : Coefficients E Ψ}
    {U : (Family E Ψ)ˣ} {P F χ D : Family E Ψ}

variable {w : Setting Ψ}

def ratioCost (w : Setting Ψ) (f : Test E) :=
  4*upper w.A f + 128*upper w.A (fixedDerivative w f)

theorem ratioCost_eq (w w' : Setting Ψ) (ha : w.A = w'.A) (f : Test E) :
    ratioCost w f = ratioCost w' f := by
  rw [ratioCost,ratioCost,ha,residue_input w w' f]

theorem Separator.defectEstimate (h : Separator U w) (k : ℕ) (v : Test E) :
    ‖action w (U.val : Family E Ψ) (defect w k v)‖ ≤
      4 * ‖action w (U.val : Family E Ψ) v‖ := by
  rw [defect]
  exact h.remainder k v

private theorem ratioNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a b c : X) :
    ‖((2:ℝ)/256) • a - ((1:ℝ)/256)^2 • b + c‖ ≤
      (1/64)*(‖a‖+‖b‖)+‖c‖ := by
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) le_rfl)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/256),
    Real.norm_of_nonneg (sq_nonneg _),mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))

theorem Separator.initial_bound (h : Separator U w) (v : Test E)
    (hU : ∀ y, ‖action w (U.val : Family E Ψ) y‖ ≤ ‖y‖) (k : ℕ) :
    ‖action w (U.val : Family E Ψ) (iterateRatio w v k)‖ ≤ upper w.A v * (w.N:ℝ)^16 := by
  rw [iterateRatio,upper,mul_comm _ ((w.N:ℝ)^16)]
  refine le_trans ?_ (B_eighth w v)
  generalize action w ((baseB E Ψ)^8) v = t
  exact (h.iterates k t).trans (hU t)

theorem iterate_weight (U : (Family E Ψ)ˣ) (w : Setting Ψ) (v : Test E) :
    action w (U.val : Family E Ψ) (iterateRatio w v w.N) = weighted U w v := by
  rw [weighted,act_pair,filter_right,iterateRatio]

theorem Separator.ratio_step (h : Separator U w) (v : Test E)
    (hr : ‖action w (U.val : Family E Ψ) (residue w v)‖ ≤ exp (-10*w.N)*‖residue w v‖)
    (k : ℕ) : ‖action w (U.val : Family E Ψ) (iterateRatio w v (k+2))‖ ≤
      (1/64)*(‖action w (U.val : Family E Ψ) (iterateRatio w v (k+1))‖ +
      ‖action w (U.val : Family E Ψ) (iterateRatio w v k)‖) +
      4*(upper w.A (fixedDerivative w v)*(w.N:ℝ)^16)*exp (-10*w.N) := by
  let Z := defect w k (residue w v)
  have hz : ‖action w (U.val : Family E Ψ) Z‖ ≤ 4 * (upper w.A
      (fixedDerivative w v) * (w.N:ℝ)^16) * exp (-10*w.N) := by
    refine (h.defectEstimate k (residue w v)).trans ?_
    have q := hr.trans (mul_le_mul_of_nonneg_left (residue_bound w v) (exp_pos _).le)
    exact (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)
  rw [ratio_identity w v k,map_add,map_sub,action_smul_real,action_smul_real]
  exact (ratioNorm _ _ _).trans (add_le_add le_rfl hz)

theorem Separator.fixed_input (h : Separator U w) (v : Test E)
    (hU : ∀ y, ‖action w (U.val : Family E Ψ) y‖ ≤ ‖y‖)
    (hr : ‖action w (U.val : Family E Ψ) (residue w v)‖ ≤ exp (-10*w.N)*‖residue w v‖) :
    ‖weighted U w v‖ ≤ ratioCost w v * price 16 * (1/3)^w.N ∧
    w.N * ‖weighted U w v‖ ≤ ratioCost w v * price 17 * (1/3)^w.N := by
  rw [← iterate_weight]
  unfold ratioCost
  exact ratio_rate (B := upper w.A v) (D := upper w.A (fixedDerivative w v))
    (fun k => ‖action w (U.val : Family E Ψ) (iterateRatio w v k)‖)
    (by unfold upper; positivity) (by unfold upper; positivity)
    (h.initial_bound v hU 0) (h.initial_bound v hU 1) (h.ratio_step v hr)

end
end OnePatch.Angular.Calculus.Realization
