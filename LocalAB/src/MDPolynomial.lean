import MDBase
import MRDefs

/-! Local annihilation of quadratic slope germs by the residue.
The conclusion holds on a neighbourhood, for each fixed base point. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*} (w : Setting Ψ)

theorem polynomial_fixedDerivative (v : Test E) (y : ℝ × E) (q : E)
    (h : QuadraticAt v y q) : ∀ᶠ z in 𝓝 q, physical (fixedDerivative w v) y z = 0 := by
  rw [fixedDerivative]
  exact polynomial_input_zero (E := E) w v y q h

theorem scaledEight_local_zero (v : Test E) (y : ℝ × E) (q : E)
    (hz : ∀ᶠ z in 𝓝 q, physical v y z = 0) : physical (scaledEight w v) y q = 0 := by
  rw [scaledEight]
  generalize (8 : ℕ) = n
  generalize (((256*s w^2)⁻¹)^2) = a
  exact scaled_baseB_pow_local_zero (E := E) w a v y q hz n

theorem polynomial_residue (v : Test E) (y : ℝ × E) (q : E)
    (h : QuadraticAt v y q) : physical (residue w v) y q = 0 := by
  rw [residue_eq]
  exact scaledEight_local_zero w (fixedDerivative w v) y q (polynomial_fixedDerivative w v y q h)

theorem polynomial_residue_germ (v : Test E) (y : ℝ × E) (q : E)
    (h : QuadraticAt v y q) : ∀ᶠ z in 𝓝 q, physical (residue w v) y z = 0 := by
  obtain ⟨c,l,B,hg⟩ := h
  filter_upwards [hg.eventually_nhds] with z hz
  exact polynomial_residue w v y z ⟨c,l,B,hz⟩

end
end OnePatch.Angular.Calculus.Realization
