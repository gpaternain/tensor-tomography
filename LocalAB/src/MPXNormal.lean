import MPXObservation
import MPHMatch

/-! Normalized synthesis in the canonical volume convention for the test space. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter OnePatch.Angular.Calculus.Realization OnePatch.Packets Module
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 170000

theorem exists_normalized_synthesis (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
    [Measure.IsAddHaarMeasure (volume : Measure (ℝ × E))] :
    ∃ L : Lp ℂ 2 (volume : Measure (ℝ × E)) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × E)),
      ∀ w : Test E, ∀ η, L (baseSlice w η) =ᵐ[volume]
        (fun y => (jac (finrank ℝ E) : ℂ)⁻¹ * basePhysical w y η) :=
  exists_physical_observation E

end
end OnePatch.Midpoint
