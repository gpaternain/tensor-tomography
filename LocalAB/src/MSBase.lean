import MSMajorant

/-! Continuous L²-valued angular slices of the canonical representative. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  [Measure.IsAddHaarMeasure (volume : Measure (ℝ × E))]

omit [Measure.IsAddHaarMeasure (volume : Measure (ℝ × E))] in
private theorem continuous_slice (v : Test E) (η : E) :
    Continuous (fun y : ℝ × E => rep v (y.1,y.2,η)) :=
  (rep v).continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))

theorem slice_memLp (v : Test E) (η : E) :
    MemLp (fun y : ℝ × E => rep v (y.1,y.2,η)) 2 volume := by
  obtain ⟨B,hB,h⟩ := slice_uniform_bound v
  apply (memLp_two_iff_integrable_sq_norm (continuous_slice v η).aestronglyMeasurable).mpr
  apply hB.mono' ((continuous_slice v η).norm.pow 2).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact h η y

def baseSlice (v : Test E) (η : E) : Lp ℂ 2 (volume : Measure (ℝ × E)) :=
  (slice_memLp v η).toLp _

theorem baseSlice_ae (v : Test E) (η : E) :
    baseSlice v η =ᵐ[volume] (fun y : ℝ × E => rep v (y.1,y.2,η)) :=
  (slice_memLp v η).coeFn_toLp

theorem baseSlice_sub (u v : Test E) (η : E) :
    baseSlice (u-v) η = baseSlice u η - baseSlice v η := by
  apply Lp.ext
  filter_upwards [baseSlice_ae (u-v) η,baseSlice_ae u η,baseSlice_ae v η,
    Lp.coeFn_sub (baseSlice u η) (baseSlice v η)] with y huv hu hv h
  rw [h,Pi.sub_apply,huv,hu,hv,map_sub,SchwartzMap.sub_apply]

theorem baseSlice_norm_sq (v : Test E) (η : E) :
    ‖baseSlice v η‖^2 = ∫ y : ℝ × E, ‖rep v (y.1,y.2,η)‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [baseSlice_ae v η] with y h
  rw [h,real_inner_self_eq_norm_sq]

private theorem baseSlice_distance_sq (v : Test E) (η ξ : E) :
    ‖baseSlice v η - baseSlice v ξ‖^2 =
      ∫ y : ℝ × E, ‖rep v (y.1,y.2,η) - rep v (y.1,y.2,ξ)‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [baseSlice_ae v η,baseSlice_ae v ξ,
    Lp.coeFn_sub (baseSlice v η) (baseSlice v ξ)] with y hη hξ h
  rw [h,Pi.sub_apply,hη,hξ,real_inner_self_eq_norm_sq]

theorem continuous_baseSlice (v : Test E) : Continuous (baseSlice v) := by
  obtain ⟨B,hB,h⟩ := slice_uniform_bound v
  apply continuous_iff_continuousAt.mpr
  intro ξ
  have hc : Continuous fun η => ‖baseSlice v η - baseSlice v ξ‖^2 := by
    simp_rw [baseSlice_distance_sq]
    apply continuous_of_dominated (bound := fun y => 4 * B y) _ _ (hB.const_mul 4)
    · filter_upwards with y
      exact (((rep v).continuous.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))).sub
        continuous_const).norm.pow 2
    · intro η
      exact (((continuous_slice v η).sub (continuous_slice v ξ)).norm.pow 2).aestronglyMeasurable
    · intro η
      filter_upwards with y
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
      nlinarith only [h η y,h ξ y,sq_nonneg
        (‖rep v (y.1,y.2,η)‖ - ‖rep v (y.1,y.2,ξ)‖)]
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),Real.sqrt_zero] using hc.sqrt.tendsto ξ

end
end OnePatch.Angular.Calculus.Realization
