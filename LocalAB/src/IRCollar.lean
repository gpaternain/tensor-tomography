import IRCollarStrict
import IRLarger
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

/-- The original nontrapping hypothesis suffices on all nearby balls. -/
theorem collar_escape [FiniteDimensional ℝ E]
    (hc : Continuous φ) (he : Escapes φ) :
    ∀ᶠ r in 𝓝 (1:ℝ), Escape φ (radial r) := by
  obtain ⟨R,hR⟩ := collar_bound hc he
  filter_upwards [hR,lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with r hr hp z hz hu
  obtain ⟨a,b,_,ha,hb,_,h₁,h₂⟩ := hr z ((radial_le hp _).mp hz.le) hu
  have pos (x : E) (hx : r < ‖x‖) : 0 < radial r x := by
    by_contra! h
    have hh := (radial_le hp x).mp h
    rw [mem_closedBall,dist_zero_right] at hh
    exact not_le_of_gt hx hh
  exact ⟨a,b,ha,hb,pos _ h₁,pos _ h₂⟩

/-- The smooth unit evolution and the entry coordinates are available
over every sufficiently small enlargement of the original ball. -/
theorem collar_evolution [FiniteDimensional ℝ E]
    (hs : ContDiff ℝ ∞ φ) (h0 : ∀ z, φ (0,z) = z)
    (hv : ∀ t z, ‖(φ (t,z)).2‖ = ‖z.2‖)
    (law : ∀ (t s : ℝ) (z : E × E), φ (s,φ (t,z)) = φ (t+s,z))
    (ode : ∀ᶠ r in 𝓝 (1:ℝ), ∀ (s : ℝ) (z : E × E), (φ (s,z)).1 ∈ closedBall (0:E) r →
      ‖(φ (s,z)).2‖ = 1 → ∀ᶠ u in 𝓝 s,
      HasDerivAt (fun t => φ (t,z)) (geodesicField g (φ (u,z))) u)
    (he : Escapes φ) (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    (bd : StrictBoundary g ballFunction (ball (0:E) 1)) :
    ∀ᶠ r in 𝓝 (1:ℝ), UnitEvolution g φ (radial r) := by
  filter_upwards [ode,collar_escape hs.continuous he,collar_strict hσ hΓ bd]
    with r hode hesc hbd
  exact evolution hs h0 hv law
    (fun s z h => hode s z (closure_ball_subset_closedBall h)) hesc hσ hbd


end
end OnePatch.Physical.Geometry.Contour.RayBall
