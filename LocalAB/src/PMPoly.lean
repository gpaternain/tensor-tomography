import PMPolyTail
import PMPolyCorrection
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


/-- Ordered monomials of degree at most three, with their exact correction. -/
inductive SprayMonomial : Family E Ψ → Family E Ψ → Prop where
  | constant : SprayMonomial 1 0
  | linear (i : Index E) : SprayMonomial (sprayX i) (sprayQ₁ (sprayAxis i))
  | quadratic (i j : Index E) :
      SprayMonomial (sprayX i * sprayX j) (sprayE₂ (sprayAxis i) (sprayAxis j))
  | cubic (i j k : Index E) :
      SprayMonomial (sprayX i * sprayX j * sprayX k)
        (sprayE₃ (sprayAxis i) (sprayAxis j) (sprayAxis k))

variable {C : Coefficients E Ψ} {φ : Family E Ψ →+* Family E Ψ}
    {a d χ m f : Family E Ψ}

theorem SprayMonomial.identity (g : SprayMonomial m f) : SprayIdentity m f := by
  cases g with
  | constant => exact .commuting (by rw [one_mul,mul_one])
  | linear i => exact .rational_linear _
  | quadratic i j => exact .rational_quadratic _ _
  | cubic i j k => exact .rational_cubic _ _ _

theorem SprayMonomial.correction (g : SprayMonomial m f) (h : Shift C φ)
    (hd : SprayTail d) (ha : φ a = a) (hx : ∀ i : Index E, φ (sprayX i) = sprayX i)
    (c : C.has 0 1 (χ * a)) (u : ∀ i, C.has 0 1 (χ * a * sprayX i))
    (v : ∀ i j, C.has 0 1 (χ * a * sprayX i * sprayX j)) :
    Correction C.letters (shifted φ) (χ * φ (a * f * d)) := by
  have h₀ : Word C.letters tiny (χ * φ a) := by
    rw [ha]
    exact C.differential.coeffWord c
  have h₁ (i : Index E) : Word C.letters tiny (χ * φ a * φ (sprayX i)) := by
    rw [ha,hx]
    exact C.differential.coeffWord (u i)
  have h₂ (i j : Index E) :
      Word C.letters tiny (χ * φ a * φ (sprayX i) * φ (sprayX j)) := by
    rw [ha,hx,hx]
    exact C.differential.coeffWord (v i j)
  cases g with
  | constant =>
    rw [mul_zero,zero_mul,map_zero,mul_zero]
    exact .zero
  | linear i => exact h.linear_correction i h₀ (hd.word h)
  | quadratic i j => exact h.quadratic_correction i j h₀ (hd.word h) h₁
  | cubic i j k => exact h.cubic_correction i j k h₀ (hd.word h) h₁ h₂

/-- Assemble Cutoff, Correction and the exact conjugation for one term.
No bound on a coordinate without the cutoff is needed. -/
theorem SprayMonomial.estimate (g : SprayMonomial m f) (h : Shift C φ)
    (hd : SprayTail d) (comm : filterOp E Ψ * a = a * filterOp E Ψ)
    (ha : φ a = a) (hx : ∀ i : Index E, φ (sprayX i) = sprayX i)
    (c : C.has 0 1 (χ * a)) (u : ∀ i, C.has 0 1 (χ * a * sprayX i))
    (v : ∀ i j, C.has 0 1 (χ * a * sprayX i * sprayX j))
    (top : C.has 0 1 (χ * (a * m))) :
    SprayEstimate C φ χ (a * m * d) (a * f * d) := by
  refine ⟨?_,g.correction h hd ha hx c u v,g.identity.with_factors comm hd.commutes⟩
  rw [← mul_assoc χ]
  exact hd.cutoff top

end
end OnePatch.Angular.Calculus.Realization
