import MPHSchwartz
/-! The iterated inverse and its two direct transforms. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 7000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]


omit [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem joint_eq (F : 𝓢(E × E,ℂ)) (x q : E) :
    jointSynthesis F x q = synthesis (fun η => synthesis (fun ξ => F (ξ,η)) x) q := by
  have hi : Integrable (fun z : E × E => phase (-z.1) x * phase (-z.2) q * F z)
      (volume.prod volume) := by
    haveI : Measure.IsAddHaarMeasure ((volume : Measure E).prod (volume : Measure E)) :=
      Measure.prod.instIsAddHaarMeasure _ _
    haveI : FiniteDimensional ℝ (E × E) := inferInstance
    apply F.integrable.mono
    · apply Continuous.aestronglyMeasurable
      exact (show Continuous (fun z : E × E => phase (-z.1) x * phase (-z.2) q)
        by unfold phase; fun_prop).mul F.continuous
    filter_upwards with z
    simp only [norm_mul,phase_norm,one_mul,le_refl]
  rw [jointSynthesis,Measure.volume_eq_prod,integral_prod_symm _ hi]
  unfold synthesis
  apply integral_congr_ae
  filter_upwards with η
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  ring

theorem basePhysical_int (v : Test E) (y : ℝ × E) :
    Integrable (basePhysical v y) := by
  obtain ⟨G,hG⟩ := pair_schwartz v y.1
  have hi : Integrable (fun z : E × E => phase (-z.1) y.2 * G z) (volume.prod volume) := by
    haveI : Measure.IsAddHaarMeasure ((volume : Measure E).prod (volume : Measure E)) :=
      Measure.prod.instIsAddHaarMeasure _ _
    haveI : FiniteDimensional ℝ (E × E) := inferInstance
    apply G.integrable.mono
    · apply Continuous.aestronglyMeasurable
      exact (show Continuous (fun z : E × E => phase (-z.1) y.2)
        by unfold phase; fun_prop).mul G.continuous
    filter_upwards with z
    simp only [norm_mul,phase_norm,one_mul,le_refl]
  unfold basePhysical synthesis
  simp_rw [hG]
  exact hi.integral_prod_right.const_mul _

theorem basePhysical_synthesis_int (v : Test E) (y : ℝ × E) :
    Integrable (synthesis (basePhysical v y)) := by
  obtain ⟨G,hG⟩ := pair_schwartz v y.1
  have h : synthesis (basePhysical v y) =
      fun q => (√(jac (finrank ℝ E)) : ℂ)⁻¹ * jointSynthesis G y.2 q := by
    funext q
    unfold basePhysical
    simp_rw [hG,synthesis_const,joint_eq]
  rw [h]
  exact (joint_integrable G y.2).const_mul _

theorem physical_int (v : Test E) (y : ℝ × E) :
    Integrable (physical v y) := (basePhysical_synthesis_int v y).const_mul _

theorem basePhysical_cont (v : Test E) (y : ℝ × E) : Continuous (basePhysical v y) := by
  let n := (volume : Measure E).integrablePower
  let C := (SchwartzMap.seminorm ℝ 0 0) (rep v)
  let D := (SchwartzMap.seminorm ℝ (0+n) 0) (rep v)
  have hg := (SchwartzMap.integrable_pow_neg_integrablePower (volume : Measure E)).const_mul
    (2^n * (C+D))
  unfold basePhysical synthesis
  apply continuous_const.mul
  refine continuous_of_dominated ?_ ?_ hg ?_
  · intro η
    apply Continuous.aestronglyMeasurable
    exact (show Continuous (fun ξ : E => phase (-ξ) y.2) by unfold phase; fun_prop).mul
      ((rep v).continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
  · intro η
    filter_upwards with ξ
    rw [norm_mul,phase_norm,one_mul]
    have hz : ‖ξ‖ ≤ ‖(y.1,ξ,η)‖ := (norm_fst_le (ξ,η)).trans (norm_snd_le (y.1,ξ,η))
    simpa only [pow_zero,one_mul] using
      SchwartzMap.pow_mul_le_of_le_of_pow_mul_le (k := 0) (l := n)
        (norm_nonneg ξ) (norm_nonneg (rep v (y.1,ξ,η))) ((rep v).norm_le_seminorm ℝ _)
        ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz (0+n))
          (norm_nonneg _)).trans ((rep v).norm_pow_mul_le_seminorm ℝ _ _))
  · filter_upwards with ξ
    exact continuous_const.mul ((rep v).continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))

theorem physical_analysis (v : Test E) (y : ℝ × E) : analysis (physical v y) = basePhysical v y := by
  funext η
  unfold physical
  rw [analysis_const,analysis_inversion (basePhysical_cont v y) (basePhysical_int v y)
    (basePhysical_synthesis_int v y),inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (jac_pos _).ne')]

end
end OnePatch.Angular.Calculus.Realization
