import ABLocal

/-! Two concrete specializations of the public interface.
The first exercises the zero-dimensional transverse space.
The second uses rank two and one-sided continuation alone. -/
open Set Filter Topology Metric OnePatch.Boundary OnePatch.Physical.Geometry.Contour
open OnePatch.Physical.Geometry.Contour.LocalAtlas
open scoped ContDiff
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

section Surface
local notation "E" => EuclideanSpace ℝ (Fin 2)
local instance : Fact (Module.finrank ℝ E = Module.finrank ℝ E - 1 + 1) := ⟨by simp⟩

example {A : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {a : Vel E} {p : E × Coordinates E}
    {u : E × Coordinates E → ℝ} {f : E → ℝ} {γ : ℝ → E × Coordinates E}
    (ho : IsOpen U) (hA : SmoothMetric A U) (hp : p.1 ∈ U)
    (hu : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ u z ∧ fderiv ℝ u z (field A U a z) = f z.1)
    (hw : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ u z)
    (hγ : γ 0 = p) (vel : ∀ᶠ t in 𝓝 0, HasDerivAt γ (field A U a (γ t)) t)
    (his : ∀ᶠ t in 𝓝 0, t ≠ 0 → ∀ᶠ z in 𝓝 (γ t), u z = 0) :
    ∃ r, AngularBall u p r :=
  theoremA_scalar (by simp) ho hA hp hu hw hγ vel his
end Surface

section Three
local notation "E" => EuclideanSpace ℝ (Fin 3)
local instance : Fact (Module.finrank ℝ E = Module.finrank ℝ E - 1 + 1) := ⟨by simp⟩

example {A : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {a : Vel E} {p : E × Coordinates E}
    {u : E × Coordinates E → ℝ} {f : E → E [×2]→L[ℝ] ℝ} {s : E → ℝ} {r : ℝ}
    (ho : IsOpen U) (hA : SmoothMetric A U) (hp : p.1 ∈ U)
    (hu : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ u z ∧
      fderiv ℝ u z (field A U a z) = diag (f z.1) (field A U a z).1)
    (he : AngularBall u p r)
    (side : ∀ᶠ x in 𝓝 p.1, s x < 0 → ∃ v ∈ ball p.2 r, TensorGerm A U a 1 u (x,v))
    (hs : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ s x)
    (hs0 : s p.1 = 0) (hsd : fderiv ℝ s p.1 ≠ 0)
    (ht : fderiv ℝ s p.1 (field A U a p).1 = 0) :
    TensorGerm A U a 1 u p :=
  theoremB (k := 1) (by simp) ho hA hp hu he side hs hs0 hsd ht
end Three
