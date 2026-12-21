import RInverseLocal

/-! Exponential decay for the discarded part, including the polynomial
factor of the full filtered norm. No N-dependent constant remains. -/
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

def totalBudget (A ε : ℝ) (u : Test E) :=
  √(fixedCost A u) * ((1 / ε)^16 * (Nat.factorial 16 : ℝ))

theorem totalBudget_nonneg (A ε : ℝ) (u : Test E) : 0 ≤ totalBudget A ε u := by
  unfold totalBudget
  exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Even.pow_nonneg (by exact ⟨8,rfl⟩ : Even 16) _)
    (Nat.cast_nonneg _))

theorem totalBudget_bound (u : Test E) {ε : ℝ} (hε : 0 < ε) :
    ‖action w (filterOp E Ψ) u‖ ≤ totalBudget w.A ε u * exp (ε*w.N) := by
  obtain ⟨hB,_,h⟩ := fixed_cost w u
  have ht : ‖action w (filterOp E Ψ) u‖ ≤ √(fixedCost w.A u) * (w.N:ℝ)^16 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hB,← pow_mul]
    exact h
  have h' := Extraction.polynomial_le_factorial hε zero_le_one (Nat.cast_nonneg w.N) 16
  rw [one_mul] at h'
  exact ht.trans ((mul_le_mul_of_nonneg_left h' (Real.sqrt_nonneg _)).trans_eq
    (by simp only [totalBudget,mul_assoc]))

theorem inverse_rate {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < 1/2 ∧ ∀ (w : Setting Ψ) (R : Family E Ψ) (u v : Test E) (a K : ℝ),
      3*ε*w.N ≤ a*s w →
      (∀ f, ‖action w R f‖ ≤ ‖f‖) →
      ‖v‖ ≤ ‖action w (filterOp E Ψ) u‖ →
      ‖action w (filterOp E Ψ) u - v‖ ≤ K * exp (-2*ε*w.N) →
      (∀ l : ℕ, ‖action w R (action w (Binv E Ψ ^ l) v)‖ ≤
        exp (-a * s w) * (2 / (s w)^2) ^ l * ‖v‖) →
      ‖action w R (u - inverseApprox w d u)‖ ≤
        2^8 * (K + totalBudget w.A ε u) * exp (-ε*w.N) := by
  obtain ⟨d,hd,hd',H⟩ := inverse_decay (Ψ := Ψ) (E := E) hε
  refine ⟨d,hd,hd',?_⟩
  intro w R u v a K ha hr hv hnear hsep
  apply (H w R u v a hr hsep).trans
  have ht : exp (-a*s w)*‖v‖ ≤ totalBudget w.A ε u * exp (-2*ε*w.N) := by
    apply (mul_le_mul_of_nonneg_left (hv.trans (totalBudget_bound w u hε)) (exp_pos _).le).trans
    rw [mul_left_comm,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [ha]))
      (totalBudget_nonneg _ _ _)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add hnear ht) (by positivity : (0:ℝ) ≤ 2^8)) (exp_pos _).le).trans_eq
  rw [← add_mul,← mul_assoc ((2:ℝ) ^ 8),mul_left_comm,← exp_add]
  congr 2
  ring
end
end OnePatch.Angular.Calculus.Realization
