import JSmoothField

/-! The real specialization of the derivative measurability lemma. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Function Module Metric
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 130000

variable {X Y Z : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {R : ℝ} {F : X → Y → Z}

variable [FiniteDimensional ℝ Y]

theorem param_fderiv_ae {y : Y}
    (hy : y ∈ ball 0 R) (hd : ∀ ξ, DifferentiableAt ℝ (F ξ) y)
    (hm : ∀ w ∈ ball (0:Y) R, AEStronglyMeasurable (fun ξ => F ξ w) μ) :
    AEStronglyMeasurable (fun ξ => fderiv ℝ (F ξ) y) μ :=
  field_param_fderiv_ae hy hd hm

end
end OnePatch.Midpoint
