import CubicProduct
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic

namespace OnePatch.Angular.Calculus
open Filter
noncomputable section

variable {Ω R D : Type*} [Ring R] [AddCommGroup D]
open Real MeasureTheory VectorFourier
open scoped FourierTransform RealInnerProductSpace
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def coordinate (v : E → ℂ) (i : E) (q : E) := (2*π*Complex.I) • ⟪q,i⟫ • v q

theorem fourier_coordinate {v : E → ℂ} (hv : Integrable v)
    (h : Integrable (fun q => ‖q‖ * ‖v q‖)) (x i : E) :
    HasLineDerivAt ℝ (𝓕 v) (-(𝓕 (coordinate v i) x)) x i := by
  have a : Integrable (fourierSMulRight (innerSL ℝ) v) := by
    apply (h.const_mul (2 * π * ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖)).mono'
      hv.1.fourierSMulRight
    filter_upwards with q
    simpa only [← mul_assoc] using norm_fourierSMulRight_le (innerSL ℝ) v q
  have b := (Real.hasFDerivAt_fourierIntegral hv h x).hasLineDerivAt i
  rw [Real.fourierIntegral_continuousLinearMap_apply a] at b
  have e : (fun q => fourierSMulRight (innerSL ℝ) v q i) = fun q => -coordinate v i q := by
    funext q
    rw [fourierSMulRight_apply,neg_smul]
    rfl
  have f : 𝓕 (fun q => -coordinate v i q) x = -(𝓕 (coordinate v i) x) := by
    simp only [Real.fourierIntegral_eq,smul_neg,integral_neg]
  rwa [e,f] at b

theorem fourier_sub {v w : E → ℂ} (hv : Integrable v) (hw : Integrable w) :
    𝓕 (v-w) = 𝓕 v - 𝓕 w := by
  funext x
  simp only [Real.fourierIntegral_eq,Pi.sub_apply,smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff x).2 hv)
    ((Real.fourierIntegral_convergent_iff x).2 hw)

end
end OnePatch.Angular.Calculus
