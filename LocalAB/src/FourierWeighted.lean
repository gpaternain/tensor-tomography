import FourierProduct
import FourierMoments

/-! Weighted estimate for multiplication by an inverse transform.
Here both input and output are measured in weighted frequency L². -/

namespace OnePatch.Angular
open Real MeasureTheory Filter
open scoped FourierTransform
noncomputable section
set_option maxHeartbeats 1200000
attribute [local instance 101] secondCountableTopologyEither_of_left

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

def multiplierBound (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (b j D : ℝ) : ℝ :=
  (2 * exp (1/16)) ^ |b| * (2 ^ momentOrder E b j * D * ∫ y, slopeTail E y)

theorem weighted_multiplier_inv (N : ℕ) (b j : ℝ) {s t κ D : ℝ}
    (hs : 1 ≤ s) (ht : |t| ≤ 1/4) (hk : 0 ≤ κ)
    {K : E → ℂ} (hc : Continuous K) (hK : Integrable K)
    (h₀ : ∀ y, ‖K y‖ ≤ D) (h₁ : ∀ y, ‖y‖ ^ momentOrder E b j * ‖K y‖ ≤ D)
    {u : E → H} (hu : Integrable u)
    (h₂ : Integrable (fun z => ‖slopeWeight N κ s t b j z • 𝓕 u z‖ ^ 2)) :
    let w : E → ℝ := slopeWeight N κ s t b j
    let g := 𝓕 (fun q => (𝓕⁻ K q) • u q)
    Integrable (fun x => ‖w x • g x‖ ^ 2) ∧
    (∫ x, ‖w x • g x‖ ^ 2) ≤
      multiplierBound E b j D ^ 2 * ∫ x, ‖w x • 𝓕 u x‖ ^ 2 := by
  obtain ⟨hi,hi'⟩ := kernel_moment b j hc h₀ h₁
  obtain ⟨_,ho,hl⟩ := weighted_convolution_L2 N b j hs ht hk hc.stronglyMeasurable hi
    (fourier_continuous hu).stronglyMeasurable h₂
  dsimp only
  simp_rw [fourier_product_inv hu hK]
  refine ⟨ho, hl.trans ?_⟩
  have hp : 0 ≤ ∫ y, momentKernel b j K y :=
    integral_nonneg (momentKernel_nonneg b j K)
  unfold multiplierBound
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => sq_nonneg _)
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hi' (by positivity)) _

end
end OnePatch.Angular
