import RGaussConvolution
import RGaussCombine

/-! A smooth Fourier multiplier between sharp balls. -/
open MeasureTheory MeasureTheory.Measure Filter Module Real Set
open scoped RealInnerProductSpace

namespace OnePatch.Packets
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open Leakage
set_option maxHeartbeats 1500000

namespace CutKernel
variable {s : ℝ} {K f : E → ℂ} (h : CutKernel K)
include h

theorem cut_spectrum_int (hs : 0 < s) (hi : Integrable f) :
    Integrable (analysis (smoothCut (rescale s K) f)) := by
  have hc := analysis_continuous (smoothCut_int (h.rescale_int hs) hi)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) (2*s))
  intro ξ hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hp
  apply hξ
  rw [analysis_smoothCut (h.rescale_int hs) hi, h.scale_zero hs ξ hp, zero_mul]

theorem cut_sandwich (hs : 0 < s) (hi : Integrable f) :
    lowMass s f ≤ fullMass (smoothCut (rescale s K) f) ∧
    fullMass (smoothCut (rescale s K) f) ≤ lowMass (2*s) f := by
  have hj := sq_analysis_int (smoothCut_int (h.rescale_int hs) hi) (h.cut_spectrum_int hs hi)
  constructor
  · refine integral_mono (low_int hi s) hj (fun ξ => ?_)
    dsimp only
    unfold low
    rw [analysis_smoothCut (h.rescale_int hs) hi]
    split
    · rename_i hξ
      rw [h.scale_one hs ξ hξ, one_mul]
    · simp [sq_nonneg]
  · refine integral_mono hj (low_int hi (2*s)) (fun ξ => ?_)
    dsimp only
    unfold low
    rw [analysis_smoothCut (h.rescale_int hs) hi]
    split
    · rw [norm_mul,analysis_scale hs]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (h.bound _)) 2
    · rename_i hξ
      rw [h.scale_zero hs ξ (lt_of_not_ge hξ), zero_mul]

theorem cut_parseval (hs : 0 < s) (hi : Integrable f) (hc : Continuous f)
    {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) :
    let W := smoothCut (rescale s K) f
    Integrable (fun x => ‖W x‖ ^ 2) ∧
    lowMass s f ≤ jac (finrank ℝ E) * (∫ x, ‖W x‖^2) ∧
      jac (finrank ℝ E) * (∫ x, ‖W x‖^2) ≤ lowMass (2*s) f := by
  intro W
  have hk := h.rescale_int hs
  have hw : Integrable W := smoothCut_int hk hi
  have hwc : Continuous W := smoothCut_cont hk hc hb
  have hi₂ : Integrable (fun x => ‖W x‖^2) := by
    apply (hw.norm.const_mul (∫ y, ‖rescale s K y‖ * B)).mono'
      (hwc.norm.pow 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    apply norm_integral_le_of_norm_le (hk.norm.mul_const B)
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  refine ⟨hi₂, ?_⟩
  rw [← analysis_sq hwc hw (h.cut_spectrum_int hs hi)]
  exact h.cut_sandwich hs hi

end CutKernel
end
end OnePatch.Packets
