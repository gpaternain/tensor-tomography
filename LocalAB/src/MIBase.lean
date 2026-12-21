import MSBase

/-! Slope Fourier inversion in the Hilbert space of base frequencies. -/
namespace OnePatch.Midpoint
open MeasureTheory Metric Filter OnePatch.Angular.Calculus.Realization
open scoped Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  [Measure.IsAddHaarMeasure (volume : Measure (ℝ × E))]
  {p : ℕ}

theorem integrable_base (v : Test E) (e : (Fin p → ℝ) → E) (hc : Continuous e)
    (he : ∀ η, ‖η‖ ≤ ‖e η‖) : Integrable (fun η => baseSlice v (e η)) := by
  obtain ⟨M,hM,_,hm,_,h⟩ := slice_majorant v e he
  apply hm.mono' ((continuous_baseSlice v).comp hc).aestronglyMeasurable
  filter_upwards with η
  apply (sq_le_sq₀ (norm_nonneg _) (hM η)).mp
  rw [Function.comp_apply,baseSlice_norm_sq]
  exact (h η).2

theorem baseSlice_le (v u : Test E) (η : E) {k : ℝ} (hk : 0 ≤ k)
    (hv : ∀ y : ℝ × E, ‖rep v (y.1,y.2,η)‖ ≤ k * ‖rep u (y.1,y.2,η)‖) :
    ‖baseSlice v η‖ ≤ k * ‖baseSlice u η‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,baseSlice_norm_sq,baseSlice_norm_sq,← integral_const_mul]
  have hi (w : Test E) := (memLp_two_iff_integrable_sq_norm (slice_memLp w η).1).mp (slice_memLp w η)
  apply integral_mono (hi v) ((hi u).const_mul _)
  intro y
  exact (pow_le_pow_left₀ (norm_nonneg _) (hv y) 2).trans_eq (mul_pow ..)

end
end OnePatch.Midpoint
