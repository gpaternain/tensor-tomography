import RatioScalarCommute
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! The Fourier transform of the physical coordinate q ↦ ⟪q,i⟫
times an input with integrable first moment. -/
namespace OnePatch.Angular.Calculus.SymbolAction
open Real MeasureTheory
open scoped FourierTransform RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1600000
attribute [local instance 101] secondCountableTopologyEither_of_left

variable {E D R : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [AddCommGroup D] [Ring R]

def frequencyFactor : ℂ := -(2 * (Real.pi : ℂ) * Complex.I)

theorem physical_coordinate {u : E → ℂ} (hu : Integrable u)
    (hi : Integrable (fun q => ‖q‖ * ‖u q‖)) (x i : E) :
    𝓕 (fun q => ⟪q,i⟫ • u q) x =
      frequencyFactor⁻¹ * lineDeriv ℝ (𝓕 u) x i := by
  have h := ((Real.hasFDerivAt_fourierIntegral hu hi x).hasLineDerivAt i).lineDeriv
  have hs : Integrable (VectorFourier.fourierSMulRight (innerSL ℝ) u) := by
    apply (hi.const_mul (2 * Real.pi * ‖innerSL (E := E) ℝ‖)).mono'
      hu.aestronglyMeasurable.fourierSMulRight
    filter_upwards with q
    exact (VectorFourier.norm_fourierSMulRight_le _ _ q).trans_eq (by rw [mul_assoc])
  have hn : frequencyFactor ≠ 0 := by
    unfold frequencyFactor
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  rw [h, Real.fourierIntegral_continuousLinearMap_apply hs]
  have he : (fun q => VectorFourier.fourierSMulRight (innerSL ℝ) u q i) =
      frequencyFactor • (fun q => ⟪q,i⟫ • u q) := rfl
  rw [he, Real.fourierIntegral, Real.fourierIntegral,
      VectorFourier.fourierIntegral_const_smul, Pi.smul_apply, smul_eq_mul,
      inv_mul_cancel_left₀ hn]

theorem coordinates_of_fourier {act : R →+* AddMonoid.End D} {X : E → R}
    {ft : D →+ (E → ℂ)} {test : D → E → ℂ}
    (hft : ∀ v, ft v = 𝓕 (test v))
    (hx : ∀ v i q, test (act (X i) v) q = ⟪q,i⟫ • test v q)
    (hi : ∀ v, Integrable (test v))
    (hj : ∀ v, Integrable (fun q => ‖q‖ * ‖test v q‖)) :
    Coordinates act ft frequencyFactor⁻¹ X := by
  constructor
  · intro v y i
    rw [hft]
    exact ((Real.hasFDerivAt_fourierIntegral (hi v) (hj v) y).hasLineDerivAt i).lineDifferentiableAt
  · intro v y i
    rw [hft, hft, funext (hx v i)]
    exact physical_coordinate (hi v) (hj v) y i

end
end OnePatch.Angular.Calculus.SymbolAction
