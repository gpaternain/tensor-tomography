import FourierProduct

/-! Fubini lemmas for vertical Fourier estimates at fixed base and time. -/
namespace OnePatch.Angular
open Real MeasureTheory
open scoped FourierTransform RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
attribute [local instance 101] secondCountableTopologyEither_of_left

variable {P E H : Type*} [MeasurableSpace P] {μ : Measure P} [SFinite μ]

theorem integrate_slope_estimate [MeasurableSpace E] {ν : Measure E} [SFinite ν]
    {f g : P × E → ℝ} {C : ℝ}
    (hf : Integrable f (μ.prod ν)) (hg : StronglyMeasurable g) (hn : ∀ z, 0 ≤ g z)
    (h : ∀ᵐ p ∂μ, Integrable (fun x => g (p,x)) ν ∧
      (∫ x, g (p,x) ∂ν) ≤ C * ∫ x, f (p,x) ∂ν) :
    Integrable g (μ.prod ν) ∧ (∫ z, g z ∂μ.prod ν) ≤ C * ∫ z, f z ∂μ.prod ν := by
  have h' := hf.integral_prod_left.const_mul C
  have hb : Integrable g (μ.prod ν) := by
    apply (integrable_prod_iff hg.aestronglyMeasurable).mpr
    refine ⟨h.mono fun _ hp => hp.1, ?_⟩
    simp_rw [Real.norm_of_nonneg (hn _)]
    apply h'.mono' hg.integral_prod_right'.aestronglyMeasurable
    filter_upwards [h] with p hp
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => hn _)]
    exact hp.2
  refine ⟨hb, ?_⟩
  rw [integral_prod _ hb, integral_prod _ hf, ← integral_const_mul]
  exact integral_mono_ae hb.integral_prod_left h' (h.mono fun _ hp => hp.2)

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem slope_fourier_measurable {u : P → E → H}
    (hu : StronglyMeasurable (Function.uncurry u)) :
    StronglyMeasurable (fun z : P × E => 𝓕 (u z.1) z.2) := by
  have h : StronglyMeasurable (fun r : (P × E) × E =>
      fourierChar (-⟪r.2,r.1.2⟫) • u r.1.1 r.2) := by
    have hm : StronglyMeasurable (fun r : (P × E) × E => fourierChar (-⟪r.2,r.1.2⟫)) :=
      continuous_fourierChar.stronglyMeasurable.comp_measurable
        (Continuous.measurable2 (continuous_inner (𝕜 := ℝ)) measurable_snd measurable_fst.snd).neg
    exact hm.smul (hu.comp_measurable (measurable_fst.fst.prodMk measurable_snd))
  exact h.integral_prod_right'

def slopeEnergy (N : ℕ) (b j : ℝ) (κ s t : P → ℝ) (u : P → E → H) (z : P × E) :=
  ‖slopeWeight N (κ z.1) (s z.1) (t z.1) b j z.2 • 𝓕 (u z.1) z.2‖ ^ 2

theorem slopeEnergy_measurable (N : ℕ) (b j : ℝ) {κ s t : P → ℝ}
    (hk : Measurable κ) (hs : Measurable s) (ht : Measurable t)
    {u : P → E → H} (hu : StronglyMeasurable (Function.uncurry u)) :
    StronglyMeasurable (slopeEnergy N b j κ s t u) := by
  have hw : Measurable (fun z : P × E =>
      slopeWeight N (κ z.1) (s z.1) (t z.1) b j z.2) := by
    unfold slopeWeight M slopeB lambda
    fun_prop
  exact (hw.stronglyMeasurable.smul (slope_fourier_measurable hu)).norm.pow 2

end
end OnePatch.Angular
