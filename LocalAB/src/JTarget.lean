import MLLine
namespace OnePatch.Midpoint
open MeasureTheory Filter Function Module Real Metric
open OnePatch.Physical.Geometry.Contour
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 1600000

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : ℕ}

/-- A common complex ball on which the extension is jointly smooth
in the base and slope, and holomorphic in the slope. -/
def Joint (u : X × (Fin p → ℝ) → ℂ) : Prop :=
  ∃ (W : X × (Fin p → ℂ) → ℂ) (r : ℝ), 0 < r ∧
    (∀ y ∈ ball 0 r, ∀ z ∈ ball 0 r, ContDiffAt ℝ ∞ W (y,z)) ∧
    (∀ y ∈ ball 0 r, DifferentiableOn ℂ (fun z => W (y,z)) (ball 0 r)) ∧
    (∀ y ∈ ball 0 r, ∀ x ∈ ball 0 r, W (y,realAngles x) = u (y,x))

end
end OnePatch.Midpoint
