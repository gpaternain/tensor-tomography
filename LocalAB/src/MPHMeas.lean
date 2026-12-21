import MPHInv
/-! Joint measurable representatives of the inverse integrals. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 7000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

theorem basePhysical_measurable (v : Test E) :
    StronglyMeasurable (uncurry (basePhysical v)) := by
  unfold uncurry basePhysical synthesis
  apply stronglyMeasurable_const.mul
  apply StronglyMeasurable.integral_prod_right
  apply Continuous.stronglyMeasurable
  exact (show Continuous (fun z : ((ℝ × E) × E) × E => phase (-z.2) z.1.1.2)
    by unfold phase; fun_prop).mul ((rep v).continuous.comp (by fun_prop))

theorem physical_measurable (v : Test E) :
    StronglyMeasurable (uncurry (physical v)) := by
  unfold uncurry physical synthesis
  apply stronglyMeasurable_const.mul
  apply StronglyMeasurable.integral_prod_right
  exact (show Continuous (fun z : ((ℝ × E) × E) × E => phase (-z.2) z.1.2)
    by unfold phase; fun_prop).stronglyMeasurable.mul
    ((basePhysical_measurable v).comp_measurable
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

end
end OnePatch.Angular.Calculus.Realization
