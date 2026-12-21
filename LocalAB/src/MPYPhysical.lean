import MBIFrame
import MPHMeas

/-! Evaluation of a base inverse followed by angular synthesis. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter OnePatch.Angular.Calculus.Realization
open OnePatch.Physical.Geometry.Contour OnePatch.Packets Module
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6600

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  [Measure.IsAddHaarMeasure (volume : Measure (ℝ × E))]
  {p : ℕ}
  {L : Lp ℂ 2 (volume : Measure (ℝ × E)) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × E))}

theorem observed_physical_ae (v : Test E) (b : OrthonormalBasis (Fin p) ℝ E)
    (hL : ∀ η, L (baseSlice v η) =ᵐ[volume]
      (fun y => (jac (finrank ℝ E) : ℂ)⁻¹ * basePhysical v y η)) (x : Fin p → ℝ) :
    (fun y => observed (slopeFrame b) L v x y) =ᵐ[volume]
      (fun y => physical v y (slopeFrame b x)) := by
  let c : ℂ := (jac (finrank ℝ E) : ℂ)⁻¹
  let g : (Fin p → ℝ) → (ℝ × E) → ℂ :=
    fun η y => Complex.exp (bandPhase η (realAngles x)) * (c * basePhysical v y (slopeFrame b η))
  have hm : Measurable (Function.uncurry g) := by
    have h₁ : Continuous (fun η => Complex.exp (bandPhase η (realAngles x))) :=
      Complex.continuous_exp.comp (bandPhase_cont.clm_apply continuous_const)
    have h₂ := (basePhysical_measurable v).measurable.comp
      (measurable_snd.prodMk ((slopeFrame_cont b).measurable.comp measurable_fst))
    exact (h₁.measurable.comp measurable_fst).mul (measurable_const.mul h₂)
  have he (η : Fin p → ℝ) :
      Complex.exp (bandPhase η (realAngles x)) • spectrum (slopeFrame b) L v η =ᵐ[volume]
        g η := by
    filter_upwards [Lp.coeFn_smul (Complex.exp (bandPhase η (realAngles x)))
      (L (baseSlice v (slopeFrame b η))), hL (slopeFrame b η)] with y h hy
    rw [spectrum, h, Pi.smul_apply, hy]
    rfl
  have hf := band_real_integrable (spectrum_int (L := L) (slopeFrame_cont b)
    (slopeFrame_lower b) v) x
  refine (lp2_integral_ae hf hm he).trans (Eventually.of_forall fun y => ?_)
  exact (bandIntegral_packet b (fun ξ => c * basePhysical v y ξ) x).trans
    (synthesis_const c (basePhysical v y) (slopeFrame b x))

end
end OnePatch.Midpoint
