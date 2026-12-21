import RGaussTest
import RGraph
import GraphFourier
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

open scoped FourierTransform
open OnePatch.Packets MeasureTheory.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*}

open OnePatch.Leakage

def reflectProfile (f : E → ℂ) (q : E) : ℂ := rescale (2 * Real.pi) f (-q)

omit [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem reflect_fourier (f : E → ℂ) (η : E) :
    𝓕 (reflectProfile f) η = analysis f η := by
  have hp : 0 < 2 * Real.pi := by positivity
  have h := analysis_scale hp f ((2 * Real.pi) • η)
  rw [analysis_eq,inv_smul_smul₀ hp.ne'] at h
  refine Eq.trans ?_ h
  rw [Real.fourierIntegral_eq',Real.fourierIntegralInv_eq',← integral_neg_eq_self]
  apply integral_congr_ae
  refine Eventually.of_forall fun q => ?_
  simp [reflectProfile,inner_neg_left]

omit [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem reflect_int {f : E → ℂ} (hi : Integrable f) : Integrable (reflectProfile f) :=
  ((hi.comp_smul (R := 2 * Real.pi) (by positivity)).const_mul
    (((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) : ℂ)).comp_neg

omit [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem reflect_strong {V : ℝ × E → E → ℂ} (hm : StronglyMeasurable (uncurry V)) :
    StronglyMeasurable (uncurry (fun y => reflectProfile (V y))) := by
  let a : (ℝ × E) × E → (ℝ × E) × E := fun z => (z.1,(2 * Real.pi) • (-z.2))
  have ha : Measurable a := by unfold a; fun_prop
  exact stronglyMeasurable_const.mul (hm.comp_measurable ha)

def readTime (y : ℝ × E) := if |y.1| ≤ 1/4 then y.1 else (0 : ℝ)

omit [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem readTime_meas : Measurable (readTime (E := E)) :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const)
    measurable_fst measurable_const

end
end OnePatch.Angular.Calculus.Realization
