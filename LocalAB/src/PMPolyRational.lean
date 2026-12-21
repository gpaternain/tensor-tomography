import PMPolySymbol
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

namespace PointSymbol

variable {r : Rational (Family E Ψ)} {s : Rational ℝ}
    {w : Setting Ψ} {z : Phase E} {i j k ij ik jk : Family E Ψ} {a b c ab ac bc : ℝ}

theorem rational_first
    (l : PointSymbol r.l₁ w z (s.l₁ : ℂ))
    (ha : PointSymbol i w z (Complex.I * (a : ℂ))) :
    PointSymbol (r.first i) w z (Complex.I * (s.first a : ℂ)) := by
  apply (l.mul ha).congr
  simp only [Rational.first,Complex.ofReal_mul]
  ring

theorem rational_second
    (l : PointSymbol r.l₁ w z (s.l₁ : ℂ)) (m : PointSymbol r.l₂ w z (s.l₂ : ℂ))
    (ha : PointSymbol i w z (Complex.I * (a : ℂ)))
    (hb : PointSymbol j w z (Complex.I * (b : ℂ)))
    (hab : PointSymbol ij w z (Complex.I^2 * (ab : ℂ))) :
    PointSymbol (r.second i j ij) w z (Complex.I^2 * (s.second a b ab : ℂ)) := by
  apply (((((l.mul l).add m).mul ha).mul hb).add (l.mul hab)).congr
  simp only [Rational.second,Complex.ofReal_mul,Complex.ofReal_add]
  ring

theorem rational_third
    (l : PointSymbol r.l₁ w z (s.l₁ : ℂ)) (m : PointSymbol r.l₂ w z (s.l₂ : ℂ))
    (n : PointSymbol r.l₃ w z (s.l₃ : ℂ))
    (ha : PointSymbol i w z (Complex.I * (a : ℂ)))
    (hb : PointSymbol j w z (Complex.I * (b : ℂ)))
    (hc : PointSymbol k w z (Complex.I * (c : ℂ)))
    (hab : PointSymbol ij w z (Complex.I^2 * (ab : ℂ)))
    (hac : PointSymbol ik w z (Complex.I^2 * (ac : ℂ)))
    (hbc : PointSymbol jk w z (Complex.I^2 * (bc : ℂ))) :
    PointSymbol (r.third i j k ij ik jk) w z
      (Complex.I^3 * (s.third a b c ab ac bc : ℂ)) := by
  have lm := l.mul m
  have u := ((((l.mul l).mul l).add ((lm.add lm).add lm)).add n)
  have v := ((hab.mul hc).add (hac.mul hb)).add (hbc.mul ha)
  apply ((((u.mul ha).mul hb).mul hc).add (((l.mul l).add m).mul v)).congr
  simp only [Rational.third,Complex.ofReal_mul,Complex.ofReal_add]
  ring

end PointSymbol

def sprayQ₁ (i : E) : Family E Ψ :=
  (orig E Ψ).first (sprayD i)

def sprayQ₂ (i j : E) : Family E Ψ :=
  (orig E Ψ).second (sprayD i) (sprayD j) (sprayDD i j)

def sprayQ₃ (i j k : E) : Family E Ψ :=
  (orig E Ψ).third (sprayD i) (sprayD j) (sprayD k)
    (sprayDD i j) (sprayDD i k) (sprayDD j k)

theorem sprayQ_symbols (w : Setting Ψ) {t : ℝ} (ht : |t| ≤ 1/4) (x y i j k : E) :
    let r := slopeR w.N (gap w) (s w) t y
    PointSymbol (sprayQ₁ i) w (t,x,y)
      (Complex.I * (r.first (slopeD t y i) : ℂ)) ∧
    PointSymbol (sprayQ₂ i j) w (t,x,y)
      (Complex.I^2 * (r.second (slopeD t y i) (slopeD t y j) (slopeDD t i j) : ℂ)) ∧
    PointSymbol (sprayQ₃ i j k) w (t,x,y)
      (Complex.I^3 * (r.third (slopeD t y i) (slopeD t y j) (slopeD t y k)
        (slopeDD t i j) (slopeDD t i k) (slopeDD t j k) : ℂ)) := by
  rw [← ratioScalarAt_eq w ht x y]
  obtain ⟨l,m,n⟩ := orig_logs (E := E) (Ψ := Ψ)
  have hi := sprayD_symbol w ht x y i
  have hj := sprayD_symbol w ht x y j
  have hk := sprayD_symbol w ht x y k
  have hij := sprayDD_symbol w ht x y i j
  have hik := sprayDD_symbol w ht x y i k
  have hjk := sprayDD_symbol w ht x y j k
  exact ⟨PointSymbol.rational_first (PointSymbol.real l) hi,
    PointSymbol.rational_second (PointSymbol.real l) (PointSymbol.real m) hi hj hij,
    PointSymbol.rational_third (PointSymbol.real l) (PointSymbol.real m) (PointSymbol.real n)
      hi hj hk hij hik hjk⟩

end
end OnePatch.Angular.Calculus.Realization
