import WeightedConvolution
import Mathlib.Analysis.Fourier.FourierTransform

/-! Fourier transform of a physical multiplier. The Fourier convention
is Mathlib's, with phase exp(-2πi⟪q,η⟫) and Lebesgue measure. -/

namespace OnePatch.Angular
open Real MeasureTheory
open scoped FourierTransform RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
attribute [local instance 101] secondCountableTopologyEither_of_left

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem fourier_continuous {u : E → H} (hu : Integrable u) : Continuous (𝓕 u) :=
  VectorFourier.fourierIntegral_continuous (L := innerₗ E)
    continuous_fourierChar continuous_inner hu

/-- The identity holds pointwise for every frequency and every integrable
physical input. The multiplier is the inverse Fourier transform of K. -/
theorem fourier_product_inv [CompleteSpace H] {u : E → H} (hu : Integrable u)
    {K : E → ℂ} (hK : Integrable K) (x : E) :
    𝓕 (fun q => (𝓕⁻ K q) • u q) x = ∫ y, K y • 𝓕 u (x-y) := by
  let g := fun q : E => fourierChar (-⟪q,x⟫) • u q
  have hg : Integrable g := (fourierIntegral_convergent_iff x).2 hu
  have hl : Continuous fun p : E × E => (-innerₗ E) p.1 p.2 := continuous_inner.neg
  have he (y : E) : VectorFourier.fourierIntegral fourierChar volume
      (-innerₗ E).flip g y = 𝓕 u (x-y) := by
    rw [fourierIntegral_eq, VectorFourier.fourierIntegral]
    congr 1
    funext q
    change fourierChar (- -⟪y,q⟫) • fourierChar (-⟪q,x⟫) • u q = _
    rw [neg_neg, real_inner_comm q y, inner_sub_right, neg_sub, sub_eq_add_neg,
      AddChar.map_add_eq_mul, mul_smul]
  simp_rw [← he]
  rw [← VectorFourier.integral_fourierIntegral_smul_eq_flip continuous_fourierChar hl hK hg]
  rw [fourierIntegral_eq]
  congr 1
  funext q
  change fourierChar (-⟪q,x⟫) • ((𝓕⁻ K q) • u q) = (𝓕⁻ K q) • fourierChar (-⟪q,x⟫) • u q
  exact smul_comm _ _ _

end
end OnePatch.Angular
