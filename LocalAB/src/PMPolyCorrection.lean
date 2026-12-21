import PMPolyMatch
import PMPolyShift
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
    {a d χ : Family E Ψ}

abbrev sprayX (i : Index E) : Family E Ψ := coordinate (sprayAxis i)

namespace Shift

theorem linear_correction (h : Shift C φ) (i : Index E)
    (ha : Word C.letters tiny (χ * φ a)) (hd : Word C.letters orderOne (φ d)) :
    Correction C.letters (shifted φ) (χ * φ (a * sprayQ₁ (sprayAxis i) * d)) := by
  simp only [map_mul,← mul_assoc]
  exact h.first_correction i ha hd

theorem quadratic_correction (h : Shift C φ) (i j : Index E)
    (ha : Word C.letters tiny (χ * φ a)) (hd : Word C.letters orderOne (φ d))
    (hx : ∀ p, Word C.letters tiny (χ * φ a * φ (sprayX p))) :
    Correction C.letters (shifted φ)
      (χ * φ (a * sprayE₂ (sprayAxis i) (sprayAxis j) * d)) := by
  simp only [sprayE₂,map_mul,map_add,mul_add,add_mul,← mul_assoc]
  exact .add (.add (h.first_correction j (hx i) hd) (h.first_correction i (hx j) hd))
    (h.second_correction i j ha hd)

theorem cubic_correction (h : Shift C φ) (i j k : Index E)
    (ha : Word C.letters tiny (χ * φ a)) (hd : Word C.letters orderOne (φ d))
    (hx : ∀ p, Word C.letters tiny (χ * φ a * φ (sprayX p)))
    (hxx : ∀ p q, Word C.letters tiny (χ * φ a * φ (sprayX p) * φ (sprayX q))) :
    Correction C.letters (shifted φ)
      (χ * φ (a * sprayE₃ (sprayAxis i) (sprayAxis j) (sprayAxis k) * d)) := by
  simp only [sprayE₃,map_mul,map_add,mul_add,add_mul,← mul_assoc]
  have f := ((h.first_correction k (hxx i j) hd).add
    (h.first_correction j (hxx i k) hd)).add (h.first_correction i (hxx j k) hd)
  have g := ((f.add (h.second_correction j k (hx i) hd)).add
    (h.second_correction i k (hx j) hd)).add (h.second_correction i j (hx k) hd)
  exact g.add (h.third_correction i j k ha hd)

end Shift

end
end OnePatch.Angular.Calculus.Realization
