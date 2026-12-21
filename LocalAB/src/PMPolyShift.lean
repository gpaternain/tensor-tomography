import PMPolyRational
import PMPolyWords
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

namespace Shift

theorem orig_l₁ (h : Shift C φ) :
    φ (orig E Ψ).l₁ = (shifted φ).l₁ := by
  have hn : φ (numOp E Ψ) = numOp E Ψ := h.fixConstant _
  simp only [Rational.l₁,orig,shifted,Denominator.factors,map_mul,map_add,map_ofNat,hn]

theorem orig_l₂ (h : Shift C φ) :
    φ (orig E Ψ).l₂ = (shifted φ).l₂ := by
  have hn : φ (numOp E Ψ) = numOp E Ψ := h.fixConstant _
  simp only [Rational.l₂,orig,shifted,Denominator.factors,map_mul,map_add,map_ofNat,hn,map_neg]

theorem orig_l₃ (h : Shift C φ) :
    φ (orig E Ψ).l₃ = (shifted φ).l₃ := by
  have hn : φ (numOp E Ψ) = numOp E Ψ := h.fixConstant _
  simp only [Rational.l₃,orig,shifted,Denominator.factors,map_mul,map_add,map_ofNat,hn]

theorem sprayQ₁_map (h : Shift C φ) (i : E) :
    φ (sprayQ₁ i) = (shifted φ).first (φ (sprayD i)) := by
  simp only [sprayQ₁,Rational.first,map_mul,h.orig_l₁]

theorem sprayQ₂_map (h : Shift C φ) (i j : E) :
    φ (sprayQ₂ i j) = (shifted φ).second (φ (sprayD i)) (φ (sprayD j))
      (φ (sprayDD i j)) := by
  simp only [sprayQ₂,Rational.second,map_add,map_mul,h.orig_l₁,h.orig_l₂]

theorem sprayQ₃_map (h : Shift C φ) (i j k : E) :
    φ (sprayQ₃ i j k) = (shifted φ).third (φ (sprayD i)) (φ (sprayD j)) (φ (sprayD k))
      (φ (sprayDD i j)) (φ (sprayDD i k)) (φ (sprayDD j k)) := by
  simp only [sprayQ₃,Rational.third,map_add,map_mul,h.orig_l₁,h.orig_l₂,h.orig_l₃]

variable {a d : Family E Ψ}

theorem first_correction (h : Shift C φ) (i : Index E)
    (ha : Word C.letters tiny a) (hd : Word C.letters orderOne d) :
    Correction C.letters (shifted φ) (a * φ (sprayQ₁ (sprayAxis i)) * d) := by
  rw [h.sprayQ₁_map]
  exact .first ha hd (h.sprayD_word i)

theorem second_correction (h : Shift C φ) (i j : Index E)
    (ha : Word C.letters tiny a) (hd : Word C.letters orderOne d) :
    Correction C.letters (shifted φ) (a * φ (sprayQ₂ (sprayAxis i) (sprayAxis j)) * d) := by
  rw [h.sprayQ₂_map]
  exact .second ha hd (h.sprayD_word i) (h.sprayD_word j) (h.sprayDD_word i j)

theorem third_correction (h : Shift C φ) (i j k : Index E)
    (ha : Word C.letters tiny a) (hd : Word C.letters orderOne d) :
    Correction C.letters (shifted φ)
      (a * φ (sprayQ₃ (sprayAxis i) (sprayAxis j) (sprayAxis k)) * d) := by
  rw [h.sprayQ₃_map]
  exact .third ha hd (h.sprayD_word i) (h.sprayD_word j) (h.sprayD_word k)
    (h.sprayDD_word i j) (h.sprayDD_word i k) (h.sprayDD_word j k)

end Shift

end
end OnePatch.Angular.Calculus.Realization
