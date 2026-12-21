import ICClosed
import IRCollarBound
import IVExp

namespace OnePatch.Physical.Geometry.Contour.RayBall

open Set Filter Topology Function Metric OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : Frame E} {φ : ℝ × (E × E) → E × E} {ρ : E → ℝ}

/-- Compactness extends the original closed-ball nonconjugacy to every
sufficiently small enlargement. No assumptions on the exit times of the
enlarged ball are required. -/
theorem collar_noConjugate [FiniteDimensional ℝ E] (h : UnitEvolution g φ ρ)
    (he : Escapes φ) (hρ : ∀ x ∈ closedBall (0:E) 1, ρ x < 0)
    (hσ : ∀ x, (g.σ x).IsInvertible) (hn : ClosedNoConjugate φ) :
    ∀ᶠ r in 𝓝 (1:ℝ), NoConjugate φ (radial r) := by
  have hc := h.smooth.continuous
  obtain ⟨T,hT⟩ := collar_bound hc he
  have hzero (x : E) (hx : x ∈ closedBall (0:E) 1) (v : E) (hv : ‖v‖ = 1) :
      (expDiff φ (0,x,v)).IsInvertible := by
    rw [expDiff_zero h x v (hρ x hx) hv]
    exact hσ x
  have hu := closed_noConjugate_uniform hc hn (expDiff φ) (expDiff_cont h) hzero
    (fun ht x v hv => expDiff_pos h ht x v hv) T
  filter_upwards [hu,hT,lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with r hr hrT hp
  intro z hz hv t ht hpath
  have hx := (radial_le hp _).mp hz.le
  obtain ⟨_,b,_,_,hb,hbT,_,hout⟩ := hrT z hx hv
  have hinside (s : ℝ) (hs : s ∈ Icc 0 t) : (φ (s,z)).1 ∈ closedBall (0:E) r :=
    (radial_le hp _).mp (hpath s hs).le
  have htb : t < b := by
    by_contra! hbt
    have hle := hinside b ⟨hb.le,hbt⟩
    rw [mem_closedBall,dist_zero_right] at hle
    exact not_le_of_gt hout hle
  exact hr z hx hv t ⟨ht,htb.le.trans hbT⟩ hinside

/-- An evolution on nearby balls and simplicity on the original closed
ball give an evolution with nonsingular exponential map on the same collar. -/
theorem collar_simple [FiniteDimensional ℝ E]
    (h : ∀ᶠ r in 𝓝 (1:ℝ), UnitEvolution g φ (radial r)) (he : Escapes φ)
    (hσ : ∀ x, (g.σ x).IsInvertible) (hn : ClosedNoConjugate φ) :
    ∀ᶠ r in 𝓝 (1:ℝ), UnitEvolution g φ (radial r) ∧ NoConjugate φ (radial r) := by
  have hgt : ∀ᶠ r in 𝓝[>] (1:ℝ), 1 < r := self_mem_nhdsWithin
  obtain ⟨R,hR,hu⟩ := (hgt.and (h.filter_mono nhdsWithin_le_nhds)).exists
  have hρ (x : E) (hx : x ∈ closedBall (0:E) 1) : radial R x < 0 := by
    apply (radial_neg (zero_lt_one.trans hR) x).mpr
    exact closedBall_subset_ball hR hx
  exact h.and (collar_noConjugate hu he hρ hσ hn)

end
end OnePatch.Physical.Geometry.Contour.RayBall
