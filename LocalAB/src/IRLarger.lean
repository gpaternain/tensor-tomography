import IAFlow
import IRTimeResult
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

omit [InnerProductSpace ℝ E] in
/-- Escape from a larger open set containing the original closed ball
implies escape for every marked unit trajectory over that closed ball. -/
theorem Escape.restrict (he : Escape φ ρ)
    (hp : ∀ x ∈ closedBall (0:E) 1, ρ x < 0) : Escapes φ := by
  intro z hz hu
  obtain ⟨l,r,hl,hr,h₁,h₂⟩ := he z (hp _ hz) hu
  have out (x : E) (ho : 0 < ρ x) : 1 < ‖x‖ := by
    by_contra! h
    exact (not_le_of_gt ho) (hp x (by rw [mem_closedBall,dist_zero_right]; exact h)).le
  exact ⟨l,r,hl,hr,out _ h₁,out _ h₂⟩

/-- Assemble the unit-flow data on an arbitrary larger domain. -/
theorem evolution [FiniteDimensional ℝ E]
    (hs : ContDiff ℝ ∞ φ) (h0 : ∀ z, φ (0,z) = z)
    (hv : ∀ t z, ‖(φ (t,z)).2‖ = ‖z.2‖)
    (law : ∀ (t s : ℝ) (z : E × E), φ (s,φ (t,z)) = φ (t+s,z))
    (ode : ∀ (s : ℝ) (z : E × E), (φ (s,z)).1 ∈ closure O →
      ‖(φ (s,z)).2‖ = 1 → ∀ᶠ r in 𝓝 s,
      HasDerivAt (fun t => φ (t,z)) (geodesicField g (φ (r,z))) r)
    (he : Escape φ ρ) (hσ : ContDiff ℝ ∞ g.σ)
    (bd : StrictBoundary g ρ O) : UnitEvolution g φ ρ := by
  refine ⟨hs,h0,hv,law,?_,?_⟩
  · intro t z hz hu
    exact (ode t z (subset_closure ((bd.2.1 _).mpr hz)) ((hv t z).trans hu)).self_of_nhds
  · intro z hz hu
    exact times_spec hs h0 hv law ode he hσ bd ((bd.2.1 _).mpr hz) hu


end
end OnePatch.Physical.Geometry.Contour.RayBall
