import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

namespace OnePatch.Midpoint
open MeasureTheory Filter Function Module Metric
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 130000

variable {𝕜 : Type} [RCLike 𝕜] {X Y Z : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {R : ℝ} {F : X → Y → Z}

private theorem field_direction_ae {y : Y}
    (hy : y ∈ ball 0 R) (hd : ∀ ξ, DifferentiableAt 𝕜 (F ξ) y)
    (hm : ∀ w ∈ ball (0:Y) R, AEStronglyMeasurable (fun ξ => F ξ w) μ) (v : Y) :
    AEStronglyMeasurable (fun ξ => fderiv 𝕜 (F ξ) y v) μ := by
  classical
  let q := fun (t : 𝕜) (ξ : X) =>
    if y+t • v ∈ ball (0:Y) R then t⁻¹ • (F ξ (y+t • v) - F ξ y) else 0
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:𝕜)) (f := q) ?_ ?_
  · intro t
    by_cases ht : y+t • v ∈ ball (0:Y) R
    · simpa only [q,if_pos ht] using ((hm _ ht).sub (hm y hy)).const_smul (t⁻¹)
    · simp only [q,if_neg ht]
      exact aestronglyMeasurable_const
  · filter_upwards with ξ
    apply ((hd ξ).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.congr'
    have ht : Tendsto (fun t : 𝕜 => y+t • v) (𝓝[≠] 0) (𝓝 y) :=
      ((show Continuous (fun t : 𝕜 => y+t • v) by fun_prop).tendsto' 0 y (by simp)).mono_left
        nhdsWithin_le_nhds
    filter_upwards [ht.eventually (isOpen_ball.mem_nhds hy)] with t ht'
    exact (if_pos ht').symm

variable [FiniteDimensional 𝕜 Y]

theorem field_param_fderiv_ae {y : Y}
    (hy : y ∈ ball 0 R) (hd : ∀ ξ, DifferentiableAt 𝕜 (F ξ) y)
    (hm : ∀ w ∈ ball (0:Y) R, AEStronglyMeasurable (fun ξ => F ξ w) μ) :
    AEStronglyMeasurable (fun ξ => fderiv 𝕜 (F ξ) y) μ := by
  let B := Module.finBasis 𝕜 Y
  let L := fun i => ContinuousLinearMap.smulRightL 𝕜 Y Z
    (B.coord i).toContinuousLinearMap
  have h : (fun ξ => fderiv 𝕜 (F ξ) y) =
      fun ξ => ∑ i, L i (fderiv 𝕜 (F ξ) y (B i)) := by
    funext ξ
    ext v
    rw [ContinuousLinearMap.sum_apply]
    have he := congrArg (fderiv 𝕜 (F ξ) y) (B.sum_repr v)
    rw [map_sum] at he
    simp only [map_smul] at he
    exact he.symm
  rw [h]
  exact Finset.aestronglyMeasurable_sum (f := fun i ξ => L i (fderiv 𝕜 (F ξ) y (B i)))
    Finset.univ fun i _ =>
    (L i).continuous.comp_aestronglyMeasurable (field_direction_ae hy hd hm (B i))

end
end OnePatch.Midpoint
