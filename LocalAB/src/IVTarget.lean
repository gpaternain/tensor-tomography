import IVAtlas
import SNCoordinates

/-! Geometric input for the elimination theorem on the ball. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400


open Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2 + 1)]

/-- A continuous ray label over a compact neighborhood of the closed ball
and a smooth choice of coordinates along each marked ray. -/
def HasCoordinates (g : Frame E) : Prop :=
  ∃ (K : Set E) (q₀ : Vel E × Vel E) (κ : E × Vel E → RaySpace q₀),
    IsCompact K ∧ closedBall (0:E) 1 ⊆ interior K ∧ ContinuousOn κ (K ×ˢ univ) ∧
    ∀ p, ∀ q ∈ κ '' (K ×ˢ univ), (rayAtlas p).block ∈ 𝓝 q →
      ∃ c : VelocityChart E Angles, Nonempty (RayCoordinates K g c κ (rayAtlas p) q)

end
end OnePatch.Physical.Geometry.Contour

