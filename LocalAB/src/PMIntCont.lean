import MPHSchwartz

/-! Continuity and integrability of a Schwartz marginal in one real variable. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real
open scoped RealInnerProductSpace Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6000

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

theorem marginal_continuous (F : 𝓢(X × ℝ,ℂ)) :
    Continuous (fun x => ∫ s : ℝ, F (x,s)) := by
  let n := (volume : Measure ℝ).integrablePower
  let C := (SchwartzMap.seminorm ℝ 0 0) F
  let D := (SchwartzMap.seminorm ℝ (0+n) 0) F
  have hg := (SchwartzMap.integrable_pow_neg_integrablePower (volume : Measure ℝ)).const_mul
    (2^n * (C+D))
  refine continuous_of_dominated ?_ ?_ hg ?_
  · intro x
    exact (F.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro x
    filter_upwards with s
    have hz : ‖s‖ ≤ ‖(x,s)‖ := norm_snd_le (x,s)
    simpa only [pow_zero,one_mul] using
      SchwartzMap.pow_mul_le_of_le_of_pow_mul_le (k := 0) (l := n)
        (norm_nonneg s) (norm_nonneg (F (x,s))) (F.norm_le_seminorm ℝ _)
        ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz (0+n))
          (norm_nonneg _)).trans (F.norm_pow_mul_le_seminorm ℝ _ _))
  · filter_upwards with s
    exact F.continuous.comp (continuous_id.prodMk continuous_const)

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

theorem marginal_integrable (F : 𝓢(X × ℝ,ℂ)) :
    Integrable (fun x => ∫ s : ℝ, F (x,s)) := by
  haveI : Measure.IsAddHaarMeasure ((volume : Measure X).prod (volume : Measure ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hi : Integrable F (volume.prod volume) := F.integrable
  exact hi.integral_prod_left

end
end OnePatch.Angular.Calculus.Realization
