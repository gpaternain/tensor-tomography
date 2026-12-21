import MPHSchwartz
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! Fourier synthesis of the frequency coordinate operator. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6200

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


theorem synthesis_coordinate (f : 𝓢(E,ℂ)) (d z : E) :
    synthesis (fun x => -Complex.I * fderiv ℝ f x d) z =
      (⟪d,z⟫ : ℂ) * synthesis f z := by
  have hi : Integrable (fderiv ℝ f) := (SchwartzMap.fderivCLM ℝ f).integrable
  have hf := Real.fourierIntegral_fderiv f.integrable (fun _ => f.differentiableAt) hi
  rw [synthesis_const,synthesis_eq,← Real.fourierIntegral_continuousLinearMap_apply hi,hf,
    VectorFourier.fourierSMulRight_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.neg_apply,show innerSL ℝ ((2 * π)⁻¹ • z) d = ⟪(2 * π)⁻¹ • z,d⟫ from rfl,real_inner_smul_left,real_inner_comm z,
    smul_eq_mul,Complex.real_smul,synthesis_eq]
  simp only [Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_ofNat]
  have h : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  generalize 𝓕 (⇑f) ((2 * π)⁻¹ • z) = W
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

end
end OnePatch.Angular.Calculus.Realization
