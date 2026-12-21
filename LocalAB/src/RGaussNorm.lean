import RGaussReal

/-! Global energy in mixed physical and Fourier variables. -/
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


variable {V : ℝ × E → E → ℂ} {v : Test E}

theorem Matches.full_eq (h : Matches V v)
    (hi : Integrable (fun z : (ℝ × E) × E => ‖analysis (V z.1) z.2‖ ^ 2)
      (volume.prod volume)) :
    (∫ y, fullMass (V y)) = ‖v‖ ^ 2 := by
  have hj : Integrable (fun z : Phase E => ‖rep v z‖^2) := by
    simpa only [real_inner_self_eq_norm_sq] using integrable_rep v v
  have he : ‖v‖^2 = ∫ z : Phase E, ‖rep v z‖^2 := by
    simpa only [real_inner_self_eq_norm_sq] using inner_rep v v
  rw [he, phase_slices _ hj]
  unfold fullMass
  refine Eq.trans (integral_prod _ hi).symm ?_
  rw [regroup _ hi]
  apply integral_congr_ae
  filter_upwards with t
  apply integral_congr_ae
  filter_upwards with η
  exact h.base_slice t η (rep_slice_int v t η)

omit [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem band_int_of_profile (r : ℝ)
    (hi : Integrable (fun z : (ℝ × E) × E => ‖analysis (V z.1) z.2‖^2)
      (volume.prod volume)) :
    Integrable (fun z : (ℝ × E) × E => band r (V z.1) z.2) (volume.prod volume) :=
  hi.indicator (measurableSet_le measurable_snd.norm measurable_const)

theorem Matches.restricted (h : Matches V v) (r : ℝ)
    (hi : Integrable (fun z : (ℝ × E) × E => ‖analysis (V z.1) z.2‖^2)
      (volume.prod volume)) :
    Integrable (fun y => lowMass r (V y)) ∧
    (∫ y, lowMass r (V y)) = (∫ z : Phase E, if ‖z.2.2‖ ≤ r then ‖rep v z‖^2 else 0) := by
  have hb := band_int_of_profile r hi
  have hm := hb.integral_prod_left
  have hh := h.band_eq r hb
  rw [integral_prod _ hb] at hh
  simp only [OnePatch.Packets.band_eq] at hh hm
  exact ⟨hm,hh⟩

theorem Matches.physical_le (h : Matches V v)
    (hc : ∀ y, Continuous (V y)) (hf : ∀ y, Integrable (V y))
    (ha : ∀ y, Integrable (analysis (V y)))
    (hi : Integrable (fun z : (ℝ × E) × E => ‖analysis (V z.1) z.2‖^2)
      (volume.prod volume))
    (ht : Integrable (fun z : (ℝ × E) × E => ‖V z.1 z.2‖^2) (volume.prod volume)) :
    (∫ z : (ℝ × E) × E, ‖V z.1 z.2‖^2 ∂volume.prod volume) ≤ ‖v‖ ^ 2 := by
  rw [integral_prod _ ht, ← h.full_eq hi]
  refine integral_mono ht.integral_prod_left hi.integral_prod_left (fun y => ?_)
  dsimp only
  rw [fullMass, analysis_sq (hc y) (hf y) (ha y)]
  exact le_mul_of_one_le_left (integral_nonneg (fun _ => sq_nonneg _))
    (by unfold jac; exact one_le_pow₀ (by linarith [Real.two_le_pi]))

end
end OnePatch.Angular.Calculus.Realization
