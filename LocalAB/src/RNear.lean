import RLocalEstimate
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*} {w : Setting Ψ} {u : Test E} {K C : ℝ}

theorem LaplacianBounds.fixed (h : LaplacianBounds w u K C) (j : ℕ) (hj : j ≤ 8) :
    ‖action w ((baseB E Ψ)^j) u‖ ≤ K*(w.A^2 + 2*C)^j * (w.N:ℝ)^(2*j) := by
  refine (h.binomial j (hj.trans (Nat.le_add_left _ _))).trans_eq ?_
  rw [s, mul_pow,← add_mul, mul_pow, pow_mul, mul_assoc]

set_option maxRecDepth 4800
set_option maxHeartbeats 350000

theorem LaplacianBounds.eighth (h : LaplacianBounds w u K C) :
    ‖action w ((baseB E Ψ)^8) u‖ ≤ K*(w.A^2 + 2*C)^8 * (w.N:ℝ)^16 := by
  generalize he : (8:ℕ) = j
  have ht := h.fixed j (le_of_eq he.symm)
  rw [show 2 * j = 16 by omega] at ht
  exact ht

end
end OnePatch.Angular.Calculus.Realization
