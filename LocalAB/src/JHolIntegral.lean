import JSmoothField
import MLSeries

namespace OnePatch.Midpoint
open MeasureTheory Filter Function Module Metric
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 130000

theorem hol_integral {X Z : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z] {R : ℝ} {F : X → Z → ℂ}
    (hR : 0 < R) (hd : ∀ ξ, DifferentiableOn ℂ (F ξ) (ball 0 R))
    (hm : ∀ z ∈ ball (0:Z) R, AEStronglyMeasurable (fun ξ => F ξ z) μ)
    {g : X → ℝ} (hg : Integrable g μ)
    (hb : ∀ ξ, ∀ z ∈ ball (0:Z) R, ‖F ξ z‖ ≤ g ξ) :
    DifferentiableOn ℂ (fun z => ∫ ξ, F ξ z ∂μ) (ball 0 (R/2)) := by
  intro y hy
  have hs : ball (0:Z) (R/2) ⊆ ball (0:Z) R := ball_subset_ball (half_le_self hR.le)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hy)
  have md (ξ : X) (z : Z) (hz : z ∈ ball (0:Z) R) :=
    (hd ξ).differentiableAt (isOpen_ball.mem_nhds hz)
  have hA : Integrable (fun ξ => F ξ y) μ := hg.mono' (hm y (hs hy))
    (Eventually.of_forall fun ξ => hb ξ y (hs hy))
  suffices HasFDerivAt (fun z => ∫ ξ, F ξ z ∂μ) (∫ ξ, fderiv ℂ (F ξ) y ∂μ) y from
    this.differentiableAt.differentiableWithinAt
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z ξ => F ξ z) (F' := fun z ξ => fderiv ℂ (F ξ) z) hr ?_ hA
    (field_param_fderiv_ae (hs hy) (fun ξ => md ξ y (hs hy)) hm) ?_
    (hg.div_const (R/2)) ?_
  · filter_upwards [isOpen_ball.mem_nhds (hs hy)] with z hz
    exact hm z hz
  · filter_upwards with ξ
    intro z hz
    exact cauchy_fderiv_ball hR ((norm_nonneg _).trans (hb ξ y (hs hy))) (hd ξ)
      (hb ξ) (hr' hz)
  · filter_upwards with ξ
    intro z hz
    exact (md ξ z (hs (hr' hz))).hasFDerivAt

end
end OnePatch.Midpoint
