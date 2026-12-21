import JHolIntegral
import MBISet
import MLLine
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Scalar tests on measurable subsets of the smaller closed base ball. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Function Module Metric Real OnePatch.Physical.Geometry.Contour
open scoped ContDiff Topology FourierTransform RealInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6800
variable {p : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {r : ℝ} {W : X × (Fin p → ℂ) → ℂ}
    {V : (Fin p → ℂ) → Lp ℂ 2 μ}

theorem representative_test (hr : 0 < r)
    (hd : DifferentiableOn ℂ V (ball 0 r))
    (hc : ∀ y ∈ ball 0 r, ∀ z ∈ ball 0 r, ContDiffAt ℝ ∞ W (y,z))
    (hh : ∀ y ∈ ball 0 r, DifferentiableOn ℂ (fun z => W (y,z)) (ball 0 r))
    {s : Set X} (hs : MeasurableSet s) (hf : μ s < ⊤) (hsub : s ⊆ closedBall 0 (r/2)) :
    DifferentiableOn ℂ (fun z => (∫ y in s, V z y ∂μ) - ∫ y in s, W (y,z) ∂μ)
      (ball 0 (r/2/2)) := by
  haveI := FiniteDimensional.proper ℝ X
  have hX : closedBall (0:X) (r/2) ⊆ ball 0 r := closedBall_subset_ball (half_lt_self hr)
  have hZ : closedBall (0:Fin p → ℂ) (r/2) ⊆ ball 0 r := closedBall_subset_ball (half_lt_self hr)
  let K := closedBall (0:X) (r/2) ×ˢ closedBall (0:Fin p → ℂ) (r/2)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hW : ContinuousOn W K := fun y hy =>
    (hc _ (hX hy.1) _ (hZ hy.2)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hW
  let A := innerSL ℂ (indicatorConstLp 2 hs hf.ne (1 : ℂ))
  have hA : (fun z => ∫ y in s, V z y ∂μ) = A ∘ V := by
    funext z
    exact (L2.inner_indicatorConstLp_one hs hf.ne (V z)).symm
  refine DifferentiableOn.sub (f := fun z => ∫ y in s, V z y ∂μ)
    (g := fun z => ∫ y in s, W (y,z) ∂μ) ?_ ?_
  · rw [hA]
    exact A.differentiable.comp_differentiableOn (hd.mono (ball_subset_ball (by linarith)))
  let F := fun y z => s.indicator (fun x => W (x,z)) y
  have he : (fun z => ∫ y in s, W (y,z) ∂μ) = fun z => ∫ y in s, F y z ∂μ := by
    funext z
    apply setIntegral_congr_fun hs
    intro y hy
    exact (Set.indicator_of_mem hy (fun x => W (x,z))).symm
  rw [he]
  have hi : Integrable (fun _ => C) (μ.restrict s) := integrableOn_const.mpr (Or.inr hf)
  refine hol_integral (F := F) (half_pos hr) ?_ ?_ hi ?_
  · intro y
    by_cases hy : y ∈ s
    · simp only [F,Set.indicator_of_mem hy]
      exact (hh y (hX (hsub hy))).mono (ball_subset_ball (half_le_self hr.le))
    · simp only [F,Set.indicator_of_not_mem hy]
      exact differentiableOn_const _
  · intro z hz
    have hcont : ContinuousOn (fun y => W (y,z)) s := fun y hy =>
      ((hc y (hX (hsub hy)) z (hZ (ball_subset_closedBall hz))).continuousAt.comp (f := fun t : X => (t,z)) (x := y)
        (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
    exact (hcont.aestronglyMeasurable hs).congr
      ((ae_restrict_mem hs).mono fun y hy => (Set.indicator_of_mem hy (fun x => W (x,z))).symm)
  · intro y z hz
    have h0 : 0 ≤ C := (norm_nonneg _).trans (hC (0,0)
      ⟨mem_closedBall_self (half_pos hr).le,mem_closedBall_self (half_pos hr).le⟩)
    by_cases hy : y ∈ s
    · simp only [F,Set.indicator_of_mem hy]
      exact hC _ ⟨hsub hy,ball_subset_closedBall hz⟩
    · simp only [F,Set.indicator_of_not_mem hy,norm_zero]
      exact h0

end
end OnePatch.Midpoint
