import IAPole

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400

/-- Oriented ray labels excluding a single exterior reference pair. -/
abbrev RaySpace {E : Type} [NormedAddCommGroup E] (q₀ : Vel E × Vel E) :=
  {q : Vel E × Vel E // q ≠ q₀}

end
end OnePatch.Physical.Geometry.Contour

