import RCoordinate
import RatioScalarMode
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

open SymbolAction ProductRule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*}
set_option maxRecDepth 4000
set_option maxHeartbeats 3500000

theorem coordinate_ratios (w : Setting Ψ) (t : ℝ) (ht : |t| ≤ 1/4)
    (x i j k : E) (u : Test E) (y : E) :
    let W := filterOp E Ψ
    let V := recoverOp E Ψ
    let p := w.mode t ht y x
    let π := slice t x
    π (action w (q₁ W V (coordinate i)) u) y =
      Complex.I * (p.q₁ i : ℂ) * π u y ∧
    π (action w (q₂ W V (coordinate i) (coordinate j)) u) y =
      Complex.I^2 * (p.q₂ i j : ℂ) * π u y ∧
    π (action w (q₃ W V (coordinate i) (coordinate j) (coordinate k)) u) y =
      Complex.I^3 * (p.q₃ i j k : ℂ) * π u y := by
  intro W V p π
  obtain ⟨a,b,c⟩ := normalized_commutators (N := w.N) (gap_nonneg w) (s_one w)
    (coordinates w t x) (filter_slice w ht x) (recover_slice w ht x) i j k
  have e := slopeW_quotients w.N t (gap_nonneg w) (s_one w) y i j k
  have h₁ := a u y
  have h₂ := b u y
  have h₃ := c u y
  dsimp only at e h₁ h₂ h₃
  rw [neg_neg,← e.1] at h₁
  rw [neg_neg,← e.2.1] at h₂
  rw [neg_neg,← e.2.2] at h₃
  exact ⟨h₁,h₂,h₃⟩

theorem cubic_identity (i j k : E) :
    let W := filterOp E Ψ
    let V := recoverOp E Ψ
    let X : Family E Ψ := coordinate i
    let Y : Family E Ψ := coordinate j
    let Z : Family E Ψ := coordinate k
    W * (X*Y*Z) * V = X*Y*Z + e₃ W V X Y Z :=
  third filter_unit.1 _ _ _

end
end OnePatch.Angular.Calculus.Realization
