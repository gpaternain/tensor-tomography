import SBase

namespace OnePatch.Physical.Geometry.Contour
open Filter Function Module Real OnePatch.Angular.Calculus.Realization
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6400

open OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry OnePatch.Midpoint

namespace SprayPatch
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Change the distinguished axis, then identify the transverse coordinates. -/
def K (J : (ℝ × Z) ≃L[ℝ] Plane) : Space Z ≃L[ℝ] ℝ × Plane :=
  (ContactChart.reorder Z).trans ((ContinuousLinearEquiv.refl ℝ ℝ).prod J)

/-- Base points scale with the parameter. Projective slopes stay unscaled. -/
def scale (J : (ℝ × Z) ≃L[ℝ] Plane) (ε : ℝ) :
    ((ℝ × Plane) × Plane) →L[ℝ] (Space Z × (ℝ × Z)) :=
  (ε • (K J).symm.toContinuousLinearMap).prodMap J.symm.toContinuousLinearMap

end SprayPatch
end
end OnePatch.Physical.Geometry.Contour
