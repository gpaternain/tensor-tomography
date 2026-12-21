import BRFlux
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
namespace OnePatch.RankTwo
open Set MeasureTheory Filter Topology Ray
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

variable {E : Type} [NormedAddCommGroup E] {d : E → ℝ} {O : Set E}
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

def densityMeasure (O : Set E) (d : E → ℝ) : Measure O :=
  Measure.comap Subtype.val (μ.withDensity (fun x => ENNReal.ofReal (d x)))

theorem density_rule (hO : MeasurableSet O) (hd : Continuous d) (hp : ∀ x ∈ O, 0 < d x)
    (b : E → ℝ) :
    (∫ x : O, b x.val ∂densityMeasure μ O d) = ∫ x in O, d x * b x ∂μ := by
  unfold densityMeasure
  rw [integral_subtype_comap hO b, setIntegral_withDensity_eq_setIntegral_toReal_smul
    hd.measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) b hO]
  apply setIntegral_congr_fun hO
  intro x hx
  simp only [ENNReal.toReal_ofReal (hp x hx).le,smul_eq_mul]

theorem density_open [μ.IsOpenPosMeasure] (hO : IsOpen O) (hd : Continuous d)
    (hp : ∀ x ∈ O, 0 < d x) : (densityMeasure μ O d).IsOpenPosMeasure := by
  constructor
  intro U hU hn hz
  unfold densityMeasure at hz
  rw [comap_subtype_coe_apply hO.measurableSet, withDensity_apply_eq_zero
    hd.measurable.ennreal_ofReal] at hz
  apply (hO.isOpenMap_subtype_val U hU).measure_ne_zero μ (hn.image _)
  apply measure_mono_null _ hz
  rintro x ⟨z,hz,rfl⟩
  exact ⟨(ENNReal.ofReal_pos.mpr (hp z z.property)).ne',z,hz,rfl⟩

theorem density_finite [IsLocallyFiniteMeasure μ] (hO : IsOpen O)
    (hK : IsCompact (closure O)) (hd : Continuous d)
    (hp : ∀ x ∈ O, 0 < d x) : IsFiniteMeasure (densityMeasure μ O d) := by
  constructor
  unfold densityMeasure
  rw [comap_subtype_coe_apply hO.measurableSet, image_univ, Subtype.range_coe,
    withDensity_apply _ hO.measurableSet]
  apply lt_top_iff_ne_top.mpr
  apply (lintegral_ofReal_ne_top_iff_integrable hd.aestronglyMeasurable _).mpr
  · exact (hd.continuousOn.integrableOn_compact hK).mono_set subset_closure
  · exact (ae_restrict_mem hO.measurableSet).mono fun x hx => (hp x hx).le

end
end OnePatch.RankTwo
