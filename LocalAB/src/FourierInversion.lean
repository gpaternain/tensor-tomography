import FourierProduct
import FourierMoments
import Mathlib.Analysis.Fourier.Inversion

/-! Pointwise Fourier formula for coefficients constant off a compact set. -/
namespace OnePatch.Angular
open Real MeasureTheory
open scoped FourierTransform
noncomputable section
set_option maxHeartbeats 1200000
attribute [local instance 101] secondCountableTopologyEither_of_left

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem kernel_integrable (b j : ℝ) {K : E → ℂ} (hc : Continuous K)
    (hi : Integrable (momentKernel b j K)) : Integrable K := by
  apply hi.mono' hc.aestronglyMeasurable
  filter_upwards with y
  exact le_mul_of_one_le_left (norm_nonneg _)
    (one_le_rpow (by simp) (by positivity))

theorem physical_product_integrable {a : E → ℂ} (ha : Continuous a)
    (hs : HasCompactSupport a) {u : E → H} (hu : Integrable u) :
    Integrable (fun q => a q • u q) := by
  obtain ⟨D,hD⟩ := hs.exists_bound_of_continuous ha
  apply (hu.norm.const_mul D).mono' (ha.aestronglyMeasurable.smul hu.1)
  filter_upwards with q
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hD q) (norm_nonneg _)

theorem physical_constant_product (c : ℂ) {a : E → ℂ} (ha : Continuous a)
    (hs : HasCompactSupport a) {u : E → H} (hu : Integrable u) (x : E) :
    𝓕 (fun q => (c + a q) • u q) x =
      c • 𝓕 u x + 𝓕 (fun q => a q • u q) x := by
  have eq : (fun q => (c + a q) • u q) = (c • u) + (fun q => a q • u q) := by
    ext q
    simp only [Pi.smul_apply, Pi.add_apply, add_smul]
  rw [eq, Real.fourierIntegral, VectorFourier.fourierIntegral_add
    continuous_fourierChar continuous_inner (hu.smul c)
      (physical_product_integrable ha hs hu), VectorFourier.fourierIntegral_const_smul]
  rfl

theorem fourier_product [CompleteSpace H] {a : E → ℂ} (ha : Continuous a)
    (hs : HasCompactSupport a) (hK : Integrable (𝓕 a))
    {u : E → H} (hu : Integrable u) (x : E) :
    𝓕 (fun q => a q • u q) x = ∫ y, 𝓕 a y • 𝓕 u (x-y) := by
  have h := fourier_product_inv hu hK x
  rwa [ha.fourier_inversion (ha.integrable_of_hasCompactSupport hs) hK] at h

end
end OnePatch.Angular
