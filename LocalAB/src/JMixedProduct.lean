import MLSeries
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ContDiff.Bounds

namespace OnePatch.Midpoint
open Filter Set Metric Complex MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5800
variable {Z F : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem derivative_projection {s : Set B} (hs : IsOpen s) {f : B → ℂ}
    (hf : ContDiffOn ℝ ∞ f s) (P : A →L[ℝ] B) (hp : ‖P‖ ≤ 1)
    {y : A} (hy : P y ∈ s) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (f ∘ P) y‖ ≤ ‖iteratedFDeriv ℝ n f (P y)‖ := by
  have ho := hs.preimage P.continuous
  have hw : y ∈ P ⁻¹' s := hy
  rw [← iteratedFDerivWithin_of_isOpen n ho hw, P.iteratedFDerivWithin_comp_right
    hf hs.uniqueDiffOn ho.uniqueDiffOn hy (mod_cast le_top),
    iteratedFDerivWithin_of_isOpen n hs hy]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact Finset.prod_le_one (fun i _ => norm_nonneg _) (fun i _ => hp)

theorem local_product_le {s : Set A} (hs : IsOpen s) {f g : A → ℂ}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    {y : A} (hy : y ∈ s) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun u => f u * g u) y‖ ≤
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f y‖ *
      ‖iteratedFDeriv ℝ (n-i) g y‖ := by
  have h := norm_iteratedFDerivWithin_mul_le hf hg hs.uniqueDiffOn hy
    (n := n) (mod_cast le_top)
  simpa only [iteratedFDerivWithin_of_isOpen _ hs hy] using h

end
end OnePatch.Midpoint

