import RGaussConvolution
import FourierSchwartzSlope
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A fixed physical kernel with first moment and the precise required
support and plateau of its frequency multiplier. -/
open MeasureTheory MeasureTheory.Measure Filter Module Real Set
open scoped RealInnerProductSpace

namespace OnePatch.Packets
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open Leakage
open scoped FourierTransform ContDiff SchwartzMap
set_option maxHeartbeats 1700000

theorem cutKernel_exists (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ K : E → ℂ, CutKernel K := by
  let b : ContDiffBump (0:E) := ⟨1,2,by norm_num,by norm_num⟩
  let u : E → ℂ := fun x => b x
  have hc : ContDiff ℝ ∞ u := b.contDiff.continuousLinearMap_comp Complex.ofRealCLM
  have hs : HasCompactSupport u := b.hasCompactSupport.comp_left Complex.ofReal_zero
  let F := SchwartzMap.fourierTransformCLM ℂ (OnePatch.Angular.compactSlopeTest hc hs)
  have hf : Integrable (𝓕 u) := F.integrable
  have hi : Integrable u := hc.continuous.integrable_of_hasCompactSupport hs
  let t := (2 * π)⁻¹
  have ht : 0 < t := by unfold t; positivity
  let K := rescale t (𝓕 u)
  have he (ξ : E) : analysis K ξ = u ξ := by
    unfold K
    rw [analysis_scale ht, analysis_eq, hc.continuous.fourier_inversion hi hf]
    rw [show (2*π)⁻¹ = t from rfl, smul_inv_smul₀ ht.ne']
  refine ⟨K, ?_, (hf.comp_smul ht.ne').const_mul _, ?_, ?_, ?_, ?_⟩
  · have := OnePatch.Angular.fourier_continuous hi
    unfold K rescale
    fun_prop
  · apply (moment_rescale ht (K := 𝓕 u) ?_).1
    simpa only [pow_one] using (F.integrable_pow_mul volume 1)
  · intro ξ hξ
    rw [he]
    unfold u
    rw [b.one_of_mem_closedBall, Complex.ofReal_one]
    simpa only [Metric.mem_closedBall, dist_zero_right] using hξ
  · intro ξ hξ
    rw [he]
    unfold u
    rw [b.zero_of_le_dist, Complex.ofReal_zero]
    simpa only [dist_zero_right] using hξ.le
  · intro ξ
    rw [he]
    unfold u
    rw [Complex.norm_of_nonneg b.nonneg]
    exact b.le_one

theorem compact_analysis {f : E → ℂ} (hc : ContDiff ℝ ∞ f) (hp : HasCompactSupport f) :
    Integrable (analysis f) := by
  have hf : Integrable (𝓕 f) :=
    (SchwartzMap.fourierTransformCLM ℂ (OnePatch.Angular.compactSlopeTest hc hp)).integrable
  have he (ξ : E) : analysis f ξ = 𝓕 f ((-(2*π)⁻¹) • ξ) := by
    rw [analysis_eq, Real.fourierIntegralInv_eq_fourierIntegral_neg, neg_smul]
  rw [funext he]
  exact hf.comp_smul (neg_ne_zero.mpr (by positivity))

end
end OnePatch.Packets
