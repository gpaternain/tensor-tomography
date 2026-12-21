import RGaussOrdered
import REnergy

/-! Mixed Fourier comparison with the actual test space. The base
Fourier transform is normalized by (2π)^(-d/2). -/

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory MeasureTheory.Measure Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
variable {Ψ : ℝ → Type*}


def slopeData (V : ℝ × E → E → ℂ) (t : ℝ) (η x : E) := analysis (V (t,x)) η

/-- Identification in the test space, with Lebesgue bases in all variables. -/
structure Matches (V : ℝ × E → E → ℂ) (v : Test E) : Prop where
  cont : ∀ t η, Continuous (slopeData V t η)
  int : ∀ t η, Integrable (slopeData V t η)
  eq : ∀ t η ξ, analysis (slopeData V t η) ξ =
    ((√(jac (finrank ℝ E))) : ℂ) * rep v (t,ξ,η)

omit [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem phase_slices (f : Phase E → ℝ) (hi : Integrable f) :
    (∫ z, f z) = ∫ t, ∫ η, ∫ x, f (t,x,η) := by
  have hj : Integrable f ((volume : Measure ℝ).prod (volume.prod volume)) := hi
  rw [volume_eq_prod, integral_prod _ hi]
  exact integral_congr_ae (hj.prod_right_ae.mono fun _ h => integral_prod_symm _ h)

omit [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem regroup (f : (ℝ × E) × E → ℝ) (hi : Integrable f (volume.prod volume)) :
    (∫ z, f z ∂volume.prod volume) = ∫ t, ∫ η, ∫ x, f ((t,x),η) := by
  let a : (ℝ × E) × E ≃ᵐ Phase E := MeasurableEquiv.prodAssoc
  have hp : MeasurePreserving a (volume.prod volume) volume := volume_preserving_prodAssoc
  have hj := (hp.integrable_comp_emb a.measurableEmbedding (g := f ∘ a.symm)).mp
    (by simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using hi)
  refine Eq.trans ?_ (phase_slices _ hj)
  simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using
    hp.integral_comp' (f ∘ a.symm)

theorem rep_slice_int (v : Test E) (t : ℝ) (η : E) :
    Integrable (fun x => rep v (t,x,η)) := by
  let m := 0 + (volume : Measure E).integrablePower
  have hc : Continuous (fun x => rep v (t,x,η)) :=
    (rep v).continuous.comp (by fun_prop : Continuous (fun x => (t,x,η)))
  have hh (x : E) : ‖x‖ ^ m * ‖rep v (t,x,η)‖ ≤ SchwartzMap.seminorm ℝ m 0 (rep v) := by
    have ht : ‖x‖ ≤ ‖(t,x,η)‖ := (norm_fst_le (x,η)).trans (norm_snd_le (t,x,η))
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ht m)
      (norm_nonneg _)).trans ((rep v).norm_pow_mul_le_seminorm ℝ m _)
  have hi := SchwartzMap.integrable_of_le_of_pow_mul_le (k := 0) (μ := volume)
    (fun x : E => (rep v).norm_le_seminorm ℝ (t,x,η)) hh hc.aestronglyMeasurable
  apply hi.mono' hc.aestronglyMeasurable
  filter_upwards with x
  simp

theorem Matches.base_slice {V : ℝ × E → E → ℂ} {v : Test E} (h : Matches V v)
    (t : ℝ) (η : E) (hi : Integrable (fun x => rep v (t,x,η))) :
    (∫ x, ‖slopeData V t η x‖^2) = ∫ ξ, ‖rep v (t,ξ,η)‖^2 := by
  have ha : Integrable (analysis (slopeData V t η)) := by
    rw [funext (h.eq t η)]
    exact hi.const_mul _
  have hh := analysis_sq (h.cont t η) (h.int t η) ha
  simp only [h.eq, norm_mul, Complex.norm_of_nonneg (sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (jac_pos _).le, integral_const_mul] at hh
  exact mul_left_cancel₀ (jac_pos _).ne' hh.symm

theorem Matches.band_eq {V : ℝ × E → E → ℂ} {v : Test E} (h : Matches V v)
    (r : ℝ)
    (hi : Integrable (fun z : (ℝ × E) × E => band r (V z.1) z.2)
      (volume.prod volume)) :
    (∫ z : (ℝ × E) × E, band r (V z.1) z.2 ∂volume.prod volume) =
      (∫ z : Phase E, if ‖z.2.2‖ ≤ r then ‖rep v z‖^2 else 0) := by
  have hj : Integrable (fun z : Phase E => ‖rep v z‖^2) := by
    simpa only [real_inner_self_eq_norm_sq] using integrable_rep v v
  have hk : Integrable (fun z : Phase E => if ‖z.2.2‖ ≤ r then ‖rep v z‖^2 else 0) :=
    hj.indicator (measurableSet_le measurable_snd.snd.norm measurable_const)
  rw [regroup _ hi, phase_slices _ hk]
  apply integral_congr_ae
  filter_upwards with t
  apply integral_congr_ae
  filter_upwards with η
  unfold band
  by_cases hp : ‖η‖ ≤ r
  · simp only [hp,if_true]
    exact h.base_slice t η (rep_slice_int v t η)
  · simp [hp]

theorem Matches.low_eq {V : ℝ × E → E → ℂ} {v : Test E} (h : Matches V v)
    (w : Setting Ψ)
    (hi : Integrable (fun z : (ℝ × E) × E => band (s w) (V z.1) z.2)
      (volume.prod volume)) :
    (∫ z : (ℝ × E) × E, band (s w) (V z.1) z.2 ∂volume.prod volume) = lowEnergy w v := by
  exact h.band_eq (s w) hi

end
end OnePatch.Angular.Calculus.Realization
