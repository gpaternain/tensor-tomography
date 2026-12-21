import MPHSchwartz

/-! Fubini and one-dimensional inversion in the time variable. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 7000

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]


def spaceSynth (F : 𝓢(ℝ × X,ℂ)) (x : X) (t : ℝ) : ℂ :=
  synthesis (fun k => F (t,k)) x

theorem spaceSynth_cont (F : 𝓢(ℝ × X,ℂ)) (x : X) : Continuous (spaceSynth F x) := by
  let n := (volume : Measure X).integrablePower
  let C := (SchwartzMap.seminorm ℝ 0 0) F
  let D := (SchwartzMap.seminorm ℝ (0+n) 0) F
  have hg := (SchwartzMap.integrable_pow_neg_integrablePower (volume : Measure X)).const_mul
    (2^n * (C+D))
  unfold spaceSynth synthesis
  refine continuous_of_dominated ?_ ?_ hg ?_
  · intro t
    apply Continuous.aestronglyMeasurable
    exact (show Continuous (fun k : X => phase (-k) x) by unfold phase; fun_prop).mul
      (F.continuous.comp (continuous_const.prodMk continuous_id))
  · intro t
    filter_upwards with k
    rw [norm_mul,phase_norm,one_mul]
    have hz : ‖k‖ ≤ ‖(t,k)‖ := norm_snd_le (t,k)
    simpa only [pow_zero,one_mul] using
      SchwartzMap.pow_mul_le_of_le_of_pow_mul_le (k := 0) (l := n)
        (norm_nonneg k) (norm_nonneg (F (t,k))) (F.norm_le_seminorm ℝ _)
        ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz (0+n))
          (norm_nonneg _)).trans (F.norm_pow_mul_le_seminorm ℝ _ _))
  · filter_upwards with k
    exact continuous_const.mul (F.continuous.comp (continuous_id.prodMk continuous_const))

private theorem modulated_integrable (F : 𝓢(ℝ × X,ℂ)) (x : X) (σ : ℝ) :
    Integrable (fun z : ℝ × X => phase (-z.1) σ * phase (-z.2) x * F z)
      (volume.prod volume) := by
  haveI : Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure X)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  apply F.integrable.mono
  · apply Continuous.aestronglyMeasurable
    exact (show Continuous (fun z : ℝ × X => phase (-z.1) σ * phase (-z.2) x)
      by unfold phase; fun_prop).mul F.continuous
  filter_upwards with z
  simp only [norm_mul,phase_norm,one_mul,le_refl]

theorem spaceSynth_int (F : 𝓢(ℝ × X,ℂ)) (x : X) : Integrable (spaceSynth F x) := by
  have h := (modulated_integrable F x 0).integral_prod_left
  refine h.congr (Eventually.of_forall fun t => ?_)
  simp [spaceSynth,synthesis,phase]

theorem spaceSynth_full (F : 𝓢(ℝ × X,ℂ)) (x : X) (σ : ℝ) :
    synthesis (spaceSynth F x) σ =
      ∫ z : ℝ × X, phase (-z.1) σ * phase (-z.2) x * F z := by
  rw [Measure.volume_eq_prod,integral_prod _ (modulated_integrable F x σ)]
  unfold synthesis spaceSynth
  apply integral_congr_ae
  filter_upwards with t
  rw [synthesis,← integral_const_mul]
  simp only [mul_assoc]

end
end OnePatch.Angular.Calculus.Realization
