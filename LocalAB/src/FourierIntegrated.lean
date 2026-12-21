import FourierMultiplier
import FourierFubini

/-! The multiplier bound on the full product of parameter space and
slope frequency. One can take the parameter p to be (t,x), with the
measure restricted to the required time interval. -/
namespace OnePatch.Angular
open Real MeasureTheory
open scoped FourierTransform ContDiff
noncomputable section
set_option maxHeartbeats 1600000
attribute [local instance 101] secondCountableTopologyEither_of_left

variable {P E H : Type*} [MeasurableSpace P] {μ : Measure P} [SFinite μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H]

theorem integrated_slope_multiplier (N : ℕ) (b j : ℝ)
    {κ s t : P → ℝ} (hκ : Measurable κ) (hs : Measurable s) (ht : Measurable t)
    (hr : ∀ᵐ p ∂μ, 1 ≤ s p ∧ |t p| ≤ 1/4 ∧ 0 ≤ κ p)
    {A B : ℝ} {S : Set E} (hS : IsCompact S)
    {c : P → ℂ} {a : P → E → ℂ}
    (hm : StronglyMeasurable (fun z : P × E => c z.1 + a z.1 z.2))
    (ha : ∀ᵐ p ∂μ, ‖c p‖ ≤ A ∧ ContDiff ℝ ∞ (a p) ∧ tsupport (a p) ⊆ S ∧
      ∀ n ≤ momentOrder E b j, ∀ q ∈ S, ‖iteratedFDeriv ℝ n (a p) q‖ ≤ B)
    {u : P → E → H} (hu : StronglyMeasurable (Function.uncurry u))
    (hi : ∀ᵐ p ∂μ, Integrable (u p))
    (h₂ : Integrable (slopeEnergy N b j κ s t u) (μ.prod volume)) :
    let v := fun p q => (c p + a p q) • u p q
    Integrable (slopeEnergy N b j κ s t v) (μ.prod volume) ∧
    (∫ z, slopeEnergy N b j κ s t v z ∂μ.prod volume) ≤
      slopeMultiplierSq b j A B S * ∫ z, slopeEnergy N b j κ s t u z ∂μ.prod volume := by
  let v := fun p q => (c p + a p q) • u p q
  have hv : StronglyMeasurable (Function.uncurry v) := hm.smul hu
  refine integrate_slope_estimate (C := slopeMultiplierSq b j A B S)
    (g := slopeEnergy N b j κ s t v) h₂
    (slopeEnergy_measurable N b j hκ hs ht hv)
    (fun z => sq_nonneg ‖slopeWeight N (κ z.1) (s z.1) (t z.1) b j z.2 • 𝓕 (v z.1) z.2‖) ?_
  filter_upwards [hr, ha, hi, h₂.prod_right_ae] with p hrp hap hip h₂p
  exact uniform_slope_multiplier (u := u p) (a := a p) (c := c p) N b j hrp.1 hrp.2.1 hrp.2.2 hS
    hap.1 hap.2.1 hap.2.2.1 hap.2.2.2 hip h₂p

end
end OnePatch.Angular
