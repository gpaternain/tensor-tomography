import MBISet
import MIBase
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Identify the L²-valued integral with ordinary slope synthesis almost everywhere. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter OnePatch.Angular.Calculus.Realization
open OnePatch.Physical.Geometry.Contour
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

/-- Commutation of a Bochner integral into L² with the pointwise scalar
integral of a jointly measurable family of representatives. -/
theorem lp2_integral_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SigmaFinite ν]
    {f : X → Lp ℂ 2 ν} {g : X → Y → ℂ} (hf : Integrable f μ)
    (hg : Measurable (Function.uncurry g)) (he : ∀ x, f x =ᵐ[ν] g x) :
    (fun y => (∫ x, f x ∂μ) y) =ᵐ[ν] (fun y => ∫ x, g x y ∂μ) := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · exact fun _ _ hν => lp2_local hν _
  · intro s hs hν
    exact (lp2_product_local hf hg he hs hν).integral_prod_right
  · intro s hs hν
    rw [lp2_setIntegral hf he hs hν]
    exact integral_integral_swap (lp2_product_local hf hg he hs hν)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  [Measure.IsAddHaarMeasure (volume : Measure (ℝ × E))]
  {p : ℕ}

/-- For each physical slope the analytic trace and scalar synthesis
agree outside a null set of base frequencies. -/
theorem bandIntegral_baseSlice_ae (v : Test E) (e : (Fin p → ℝ) → E)
    (hc : Continuous e) (he : ∀ η, ‖η‖ ≤ ‖e η‖) (x : Fin p → ℝ) :
    (fun y => bandIntegral (fun η => baseSlice v (e η)) (realAngles x) y) =ᵐ[volume]
      (fun y : ℝ × E => ∫ η, Complex.exp (bandPhase η (realAngles x)) *
        rep v (y.1,y.2,e η)) := by
  apply lp2_integral_ae (band_real_integrable (integrable_base v e hc he) x)
    (g := fun η (y : ℝ × E) =>
      Complex.exp (bandPhase η (realAngles x)) * rep v (y.1,y.2,e η))
  · apply Continuous.measurable
    exact (Complex.continuous_exp.comp ((bandPhase_cont.comp continuous_fst).clm_apply
      continuous_const)).mul ((rep v).continuous.comp
        ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_snd.comp continuous_snd).prodMk (hc.comp continuous_fst))))
  · intro η
    filter_upwards [Lp.coeFn_smul (Complex.exp (bandPhase η (realAngles x)))
      (baseSlice v (e η)), baseSlice_ae v (e η)] with y h hy
    rw [h, Pi.smul_apply, hy, smul_eq_mul]

end
end OnePatch.Midpoint
