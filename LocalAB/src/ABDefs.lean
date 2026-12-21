import KOneSide

/-! Local holomorphic continuation in a finite dimensional angular variable. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6500


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}

def Mixed (u : X × (Fin n → ℝ) → ℝ) (p : X × (Fin n → ℝ)) : Prop :=
  ∃ W : X × (Fin n → ℂ) → ℂ,
    (∀ᶠ z in 𝓝 (p.1, realAngles p.2), ContDiffAt ℝ ∞ W z ∧
      DifferentiableAt ℂ (fun w => W (z.1,w)) z.2) ∧
    ∀ᶠ z in 𝓝 p, W (z.1,realAngles z.2) = (u z : ℂ)

/-- The same open complex ball for all base derivatives. -/
def AngularBall (u : X × (Fin n → ℝ) → ℝ) (p : X × (Fin n → ℝ)) (r : ℝ) : Prop :=
  0 < r ∧ ∃ W : X × (Fin n → ℂ) → ℂ, ∀ᶠ x in 𝓝 p.1,
    (∀ w ∈ ball (realAngles p.2) r, ContDiffAt ℝ ∞ W (x,w) ∧
      DifferentiableAt ℂ (fun z => W (x,z)) w) ∧
    ∀ v ∈ ball p.2 r, W (x,realAngles v) = (u (x,v) : ℂ)

end
end OnePatch.Physical.Geometry.Contour

