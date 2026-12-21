import RInverseRate
import RInverseDerivatives


/-! Quantified extraction estimates for the actual retained sum. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 185000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*} (w : Setting Ψ)


open Real

theorem inverse_extraction {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < 1/2 ∧ ∀ (w : Setting Ψ) (R : Family E Ψ)
      (u v : Test E) (a K : ℝ),
      3*ε*w.N ≤ a*s w →
      (∀ f, ‖action w R f‖ ≤ ‖f‖) →
      (∀ l : ℕ, ‖action w R (action w (Binv E Ψ ^ l) v)‖ ≤
        exp (-a * s w) * (2 / (s w)^2) ^ l * ‖v‖) →
      ‖v‖ ≤ ‖action w (filterOp E Ψ) u‖ →
      ‖action w (filterOp E Ψ) u - v‖ ≤ K * exp (-2*ε*w.N) →
      ‖action w R (u - inverseApprox w d u)‖ ≤
        2^8 * (K + totalBudget w.A ε u) * exp (-ε*w.N) ∧
      ∀ L : List (Index E), L.length ≤ 2 * ⌈d * (w.N:ℝ)⌉₊ →
        ‖angleWord w L (inverseApprox w d u)‖ ≤
          totalBudget w.A ε u * exp ((log 256 + ε)*w.N) * (w.A*w.N)^L.length := by
  obtain ⟨d,hd,hd',H⟩ := inverse_rate (Ψ := Ψ) (E := E) hε
  refine ⟨d,hd,hd',?_⟩
  intro w R u v a K ha hr hsep hv hnear
  refine ⟨H w R u v a K ha hr hv hnear hsep,?_⟩
  intro L hL
  have hs := zero_lt_one.trans_le (s_one w)
  refine (kept_derivatives w d L u hL).trans ((mul_le_mul_of_nonneg_left
    (totalBudget_bound w u hε) (by positivity)).trans_eq ?_)
  rw [add_mul,exp_add,mul_comm (log 256),exp_nat_mul,exp_log (by norm_num : (0:ℝ)<256)]
  unfold s
  ring
end
end OnePatch.Angular.Calculus.Realization
