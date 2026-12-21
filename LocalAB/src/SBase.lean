import JModel

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Midpoint OnePatch.Angular.Calculus.Realization
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6500

namespace SprayPatch

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def dir (q : ℝ × Z) : Space Z := (q.1,1,q.2)

def turn (A : Acceleration Z) (z : Space Z × (ℝ × Z)) : ℝ × Z :=
  let a := A z.1 (dir z.2) (dir z.2)
  (a.1,a.2.2) - a.2.1 • z.2

def speed (A : Acceleration Z) (z : Space Z × (ℝ × Z)) : ℝ :=
  (A z.1 (dir z.2) (dir z.2)).2.1

def field (A : Acceleration Z) (z : Space Z × (ℝ × Z)) :
    Space Z × (ℝ × Z) := (dir z.2, turn A z)

def affine (F : Space Z → ℝ × Z → ℂ) (z : Space Z × (ℝ × Z)) : Prop :=
  ∃ L : (ℝ × ℝ × Z) →L[ℝ] ℂ, ∀ᶠ q in 𝓝 z.2, F z.1 q = L (1,q)

def pde (A : Acceleration Z) (F : Space Z → ℝ × Z → ℂ)
    (f : Space Z → Space Z →L[ℝ] Space Z →L[ℝ] ℂ) (z : Space Z × (ℝ × Z)) : Prop :=
  fderiv ℝ (uncurry F) z (field A z) + (speed A z : ℂ) * F z.1 z.2 =
    f z.1 (dir z.2) (dir z.2)

def normalize (z : Space Z × Space Z) : Space Z × (ℝ × Z) :=
  (z.1, z.2.2.1⁻¹ • (z.2.1,z.2.2.2))

end SprayPatch

end
end OnePatch.Physical.Geometry.Contour
