import PMDrift

/-! The physical source equation for a transport operator with a slope
drift and a zero order term. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6400

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*} {w : Setting Ψ} {P Q χ : Family E Ψ}
    {g : ℝ × E → E → E} {a b c : ℝ × E → E → ℝ}

theorem spacetime_transport (w : Setting Ψ) (v : Test E) (y : ℝ × E) (q : E) :
    physical (action w (Realization.transport E Ψ) v) y q =
    fderiv ℝ (fun z : ℝ × E => physical v z q) y (1,q) := by
  have hl : HasDerivAt (fun h : ℝ => (y.1+h,y.2+h • q)) (1,q) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).const_add y.1).prodMk
      (((hasDerivAt_id' (0:ℝ)).smul_const q).const_add y.2)
  exact (physical_transport w v y.1 y.2 q).unique
    ((physical_spacetime_diff v q y).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp))

def driftSource (c : ℝ × E → E → ℝ) (g : ℝ × E → E → E) (b : ℝ × E → E → ℝ)
    (u : ℝ × E → E → ℂ) (y : ℝ × E) (q : E) : ℂ :=
  fderiv ℝ (fun z : ℝ × E => u z q) y (1,q) +
    (c y q : ℂ) * (fderiv ℝ (u y) q (g y q) + (b y q : ℂ) * u y q)

theorem DriftAction.transport (hP : DriftAction w P g b) (hχ : ScalarAction w χ c)
    (v : Test E) (y : ℝ × E) (q : E) :
    physical (action w (Realization.transport E Ψ + χ * P) v) y q =
      driftSource c g b (physical v) y q := by
  change physical (action w (Realization.transport E Ψ) v + action w χ (action w P v)) y q = _
  rw [physical_add,Pi.add_apply,Pi.add_apply,spacetime_transport,hχ,hP]
  rfl

theorem DriftAction.source_iff (hP : DriftAction w P g b) (hχ : ScalarAction w χ c)
    (v f : Test E) :
    action w (Realization.transport E Ψ + χ * P) v = f ↔
      ∀ y q, driftSource c g b (physical v) y q = physical f y q := by
  constructor
  · rintro rfl y q
    exact (hP.transport hχ v y q).symm
  intro h
  apply physical_injective
  funext y q
  exact (hP.transport hχ v y q).trans (h y q)

end
end OnePatch.Angular.Calculus.Realization
