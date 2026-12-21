import ICCollar
import IRCollar
import IALabel
import IRFlowData

namespace OnePatch.Physical.Geometry.Contour.RayBall

open Set Filter Topology Function Metric OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : Frame E} {φ : ℝ × (E × E) → E × E} {ρ : E → ℝ}

open Glancing

/-- Pick one enlargement and an unused outward label. A closed ball of
intermediate radius contains the original closed ball in its interior. -/
theorem surround_exists [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E = 3) (hg : GlobalFlow g φ) (he : Escapes φ)
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    (hinv : ∀ x, (g.σ x).IsInvertible)
    (bd : StrictBoundary g ballFunction (ball (0:E) 1)) (hn : ClosedNoConjugate φ) :
    ∃ (R : ℝ) (q₀ : Vel E × Vel E) (K : Set E), Surround g φ (radial R) R q₀ ∧
      IsCompact K ∧ closedBall (0:E) 1 ⊆ interior K ∧ ∀ x ∈ K, radial R x < 0 := by
  have hu := collar_evolution hg.smooth hg.init hg.speed hg.law hg.ode he hσ hΓ bd
  have hs := collar_simple hu he hinv hn
  have hgt : ∀ᶠ r in 𝓝[>] (1:ℝ), 1 < r := self_mem_nhdsWithin
  obtain ⟨R,hR,hflow,hnc⟩ := (hgt.and (hs.filter_mono nhdsWithin_le_nhds)).exists
  have hp : 0 < R := zero_lt_one.trans hR
  have hd : 0 < Module.finrank ℝ E := by rw [dim]; norm_num
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hd
  obtain ⟨q,hq⟩ := outward g (radial R) R (OnePatch.Boundary.direction v hv)
  obtain ⟨r,h₁,h₂⟩ := exists_between hR
  have hc : Continuous (radial (E := E) R) := (continuous_norm.pow 2).sub continuous_const
  refine ⟨R,q,closedBall (0:E) r,
    ⟨hflow,hnc,hc,hp,fun x => (radial_zero hp x).mp,hq⟩,isCompact_closedBall _ _,?_,?_⟩
  · exact (closedBall_subset_ball h₁).trans (interior_maximal ball_subset_closedBall isOpen_ball)
  · intro x hx
    exact (radial_neg hp x).mpr (closedBall_subset_ball h₂ hx)

end
end OnePatch.Physical.Geometry.Contour.RayBall
