import MBIPhysical
import MIObservation

/-! Scalar representatives of the base signal before applying any fixed
bounded observation. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter OnePatch.Angular.Calculus.Realization
open OnePatch.Physical.Geometry.Contour
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  [Measure.IsAddHaarMeasure (volume : Measure (ℝ × E))]
  {p : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- Apply a bounded observation to any representative of the physical synthesis. -/
theorem observed_of_representative (v : Test E) (e : (Fin p → ℝ) → E)
    (hc : Continuous e) (he : ∀ η, ‖η‖ ≤ ‖e η‖)
    (L : Lp ℂ 2 (volume : Measure (ℝ × E)) →L[ℂ] H) (x : Fin p → ℝ)
    (U : Lp ℂ 2 (volume : Measure (ℝ × E)))
    (hU : U =ᵐ[volume] (fun y : ℝ × E => ∫ η, Complex.exp (bandPhase η (realAngles x)) *
        rep v (y.1,y.2,e η))) : observed e L v x = L U := by
  have h : U = bandIntegral (fun η => baseSlice v (e η)) (realAngles x) :=
    Lp.ext (hU.trans (bandIntegral_baseSlice_ae v e hc he x).symm)
  rw [h, bandIntegral, ← L.integral_comp_comm (band_real_integrable (integrable_base v e hc he) x)]
  simp only [observed, trace, bandIntegral, spectrum, map_smul]

theorem base_synthesis_norm_sq (v : Test E) (e : (Fin p → ℝ) → E)
    (hc : Continuous e) (he : ∀ η, ‖η‖ ≤ ‖e η‖) (x : Fin p → ℝ) :
    ‖bandIntegral (fun η => baseSlice v (e η)) (realAngles x)‖^2 =
      ∫ y : ℝ × E, ‖∫ η, Complex.exp (bandPhase η (realAngles x)) *
        rep v (y.1,y.2,e η)‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [bandIntegral_baseSlice_ae v e hc he x] with y h
  rw [h,real_inner_self_eq_norm_sq]

end
end OnePatch.Midpoint
