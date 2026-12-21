import PMPolySpray
import RShift
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function ProductRule SymbolAction
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6400
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*}

variable {C : Coefficients E Ψ} {φ : Family E Ψ →+* Family E Ψ}
    {χ : Family E Ψ}

/-- The three inputs on the polynomial term in the tube theorem. -/
structure SprayEstimate (C : Coefficients E Ψ) (φ : Family E Ψ →+* Family E Ψ)
    (χ P F : Family E Ψ) : Prop where
  cutoff : Cutoff C.letters (χ * P)
  correction : Correction C.letters (shifted φ) (χ * φ F)
  identity : filterOp E Ψ * P * recoverOp E Ψ = P + F

namespace SprayEstimate

variable {P F Q G : Family E Ψ}

theorem add (h : SprayEstimate C φ χ P F) (g : SprayEstimate C φ χ Q G) :
    SprayEstimate C φ χ (P+Q) (F+G) := by
  refine ⟨?_,?_,SprayIdentity.add h.identity g.identity⟩
  · rw [mul_add]
    exact .add h.cutoff g.cutoff
  · rw [map_add,mul_add]
    exact .add h.correction g.correction

theorem zero : SprayEstimate C φ χ 0 0 := by
  constructor
  · rw [mul_zero]
    exact .low (.zero _)
  · rw [map_zero,mul_zero]
    exact .zero
  · rw [mul_zero,zero_mul,add_zero]

theorem sum {ι : Type*} (s : Finset ι) {p f : ι → Family E Ψ}
    (h : ∀ i ∈ s, SprayEstimate C φ χ (p i) (f i)) :
    SprayEstimate C φ χ (∑ i ∈ s, p i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero (C := C) (φ := φ) (χ := χ)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end SprayEstimate

end
end OnePatch.Angular.Calculus.Realization
