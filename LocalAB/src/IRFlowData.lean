import SGFlowBase
import IRRoot
namespace OnePatch.Physical.Geometry.Contour.RayBall
open Set Filter Topology Function Metric OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Projection OnePatch.Ray Glancing
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : Frame E} {φ : ℝ × (E × E) → E × E} {R : ℝ}

variable {ρ : E → ℝ} {O : Set E} {z : E × E}

/-- A complete smooth speed-preserving extension of the geodesic
flow. On unit vectors near the closed unit ball its equation is the
geodesic equation of the given frame. -/
structure GlobalFlow (g : Frame E) (φ : ℝ × (E × E) → E × E) : Prop where
  smooth : ContDiff ℝ ∞ φ
  init : ∀ z, φ (0,z) = z
  speed : ∀ t z, ‖(φ (t,z)).2‖ = ‖z.2‖
  law : ∀ (t s : ℝ) (z : E × E), φ (s,φ (t,z)) = φ (t+s,z)
  ode : ∀ᶠ r in 𝓝 (1:ℝ), ∀ (s : ℝ) (z : E × E), (φ (s,z)).1 ∈ closedBall (0:E) r →
      ‖(φ (s,z)).2‖ = 1 → ∀ᶠ u in 𝓝 s,
      HasDerivAt (fun t => φ (t,z)) (geodesicField g (φ (u,z))) u

/-- Fix once and for all an auxiliary complete extension whenever
one exists. Its values on complete chords do not involve the behavior
of the extension away from the closed ball. -/
def flow (g : Frame E) : ℝ × (E × E) → E × E := Classical.epsilon (GlobalFlow g)


end
end OnePatch.Physical.Geometry.Contour.RayBall
