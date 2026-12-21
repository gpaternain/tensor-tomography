import RConvention
import RTransferInt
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

variable {V : ℝ × E → E → ℂ} {v : Test E}

theorem Matches.sq_slope (h : Matches V v) (t : ℝ) (η : E) :
    Integrable (fun x => ‖slopeData V t η x‖ ^ 2) := by
  let f := slopeData V t η
  have ha : Integrable (analysis f) := by
    rw [show analysis f = _ from funext (h.eq t η)]
    exact (rep_slice_int v t η).const_mul _
  have he := synthesis_inversion (h.cont t η) (h.int t η) ha
  let c := jac (Module.finrank ℝ E)
  have hc : 0 < c := jac_pos _
  refine ((h.int t η).norm.const_mul ((∫ z, ‖analysis f z‖) / c)).mono'
    ((h.cont t η).norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _),sq]
  refine mul_le_mul_of_nonneg_right ((le_div_iff₀' hc).mpr ?_) (norm_nonneg _)
  have hh : ‖synthesis (analysis f) x‖ ≤ ∫ z, ‖analysis f z‖ := by
    apply norm_integral_le_of_norm_le ha.norm
    filter_upwards with z
    rw [norm_mul,phase_norm,one_mul]
  change ‖synthesis (analysis (slopeData V t η)) x‖ ≤ _ at hh
  rw [he x,norm_mul,Complex.norm_of_nonneg hc.le] at hh
  exact hh

def density (w : Setting Ψ) (b j : ℤ) (V : ℝ × E → E → ℂ) :=
  slopeEnergy w.N ((b:ℝ)+1/2) j (fun _ => gap w) (fun _ => s w) readTime
    (fun y => reflectProfile (V y))

omit [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem density_eq (w : Setting Ψ) (b j : ℤ) (V : ℝ × E → E → ℂ) (t : ℝ) (x η : E) :
    density w b j V ((t,x),η) =
    (modeAt w (t,0,η)).weight b j 0 ^ 2 * ‖slopeData V t η x‖ ^ 2 := by
  unfold density slopeEnergy slopeData
  rw [reflect_fourier,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs, Mode.vertical]
  rfl

theorem Matches.density (h : Matches V v) (hm : StronglyMeasurable (uncurry V))
    (w : Setting Ψ) (b j : ℤ) :
    Integrable (Realization.density w b j V) (volume.prod volume) ∧
    (∫ z, Realization.density w b j V z ∂volume.prod volume) = (scale E Ψ).n w b j 0 v ^ 2 := by
  change _ ∧ _ = ‖(fourier E Ψ).lift w b j 0 v‖ ^ 2
  rw [FourierData.norm_squared]
  refine transfer_density ?_ ?_ ((fourier E Ψ).weighted_integrable w b j 0 v) ?_ ?_
  · exact slopeEnergy_measurable _ _ _ measurable_const measurable_const readTime_meas
      (reflect_strong hm)
  · exact fun z => sq_nonneg _
  · intro t η
    simp_rw [density_eq]
    exact (h.sq_slope t η).const_mul _
  · intro t η
    simp_rw [density_eq]
    change _ = ∫ x, (modeAt w (t,0,η)).weight b j 0 ^ 2 * ‖rep v (t,x,η)‖ ^ 2
    rw [integral_const_mul,integral_const_mul,h.base_slice t η (rep_slice_int v t η)]

def profileSlices (Ψ : ℝ → Type*) (F : Test E → ℝ × E → E → ℂ)
    (hf : ∀ u, Matches (F u) u) (hm : ∀ u, StronglyMeasurable (uncurry (F u)))
    (hi : ∀ u y, Integrable (F u y)) :
    Slices (scale E Ψ) volume (fun u y => reflectProfile (F u y)) where
  N := Setting.N
  κ w _ := gap w
  s w _ := s w
  t := readTime
  hk _ := measurable_const
  hs _ := measurable_const
  ht := readTime_meas
  range w := Eventually.of_forall fun y =>
    ⟨s_one w,time_le (y.1,y.2,(0:E)),gap_nonneg w⟩
  measurable u := reflect_strong (hm u)
  integrable u := Eventually.of_forall fun y => reflect_int (hi u y)
  finite w b j u := ((hf u).density (hm u) w b j).1
  formula w b j u := ((hf u).density (hm u) w b j).2.symm

end
end OnePatch.Angular.Calculus.Realization
