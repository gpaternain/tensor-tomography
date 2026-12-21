import PMPolyBundle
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


/-- The last factor is either a slope derivative or the identity. -/
inductive SprayTail : Family E Ψ → Prop where
  | slope (i : Index E) : SprayTail (dirs etaProj i)
  | unit : SprayTail 1

variable {C : Coefficients E Ψ} {φ : Family E Ψ →+* Family E Ψ}
    {a d : Family E Ψ}

theorem SprayTail.commutes (r : SprayTail d) :
    filterOp E Ψ * d = d * filterOp E Ψ := by
  cases r with
  | slope i => exact filter_freqDir_commute (component i etaProj)
  | unit => rw [one_mul,mul_one]

theorem SprayTail.word (r : SprayTail d) (h : Shift C φ) :
    Word C.letters orderOne (φ d) := by
  cases r with
  | slope i => exact h.slope_word i
  | unit =>
    rw [map_one]
    exact Word.one.raise (by unfold Raises; decide)

theorem SprayTail.cutoff (r : SprayTail d) (e : C.has 0 1 a) :
    Cutoff C.letters (a * d) := by
  cases r with
  | slope i =>
    exact C.differential.cutoff e (C.self e) (Derivative.slope i)
      (freqDir_skew (component i etaProj))
  | unit =>
    rw [mul_one]
    exact .low (C.differential.coeffWord e)

end
end OnePatch.Angular.Calculus.Realization
