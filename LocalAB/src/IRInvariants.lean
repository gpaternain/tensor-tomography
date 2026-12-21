import IRAgree
import IRSpan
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

variable {ψ : ℝ × (E × E) → E × E}

/-- Failure to escape in either direction is independent of the extension. -/
theorem GlobalFlow.escapes (H : GlobalFlow g φ) (J : GlobalFlow g ψ)
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ) (he : Escapes φ) :
    Escapes ψ := by
  intro z hz hu
  obtain ⟨a,b,ha,hb,h₁,h₂⟩ := he z hz hu
  have hback : ∃ t : ℝ, t < 0 ∧ 1 < ‖(ψ (t,z)).1‖ := by
    by_contra! h
    have hc : ∀ t ∈ Icc a 0, (ψ (t,z)).1 ∈ closedBall (0:E) 1 := by
      intro t ht
      rcases ht.2.eq_or_lt with he|he
      · rw [he,J.init]
        exact hz
      · rw [mem_closedBall,dist_zero_right]
        exact h t he
    have hA : (ψ (a,z)).1 ∈ closedBall (0:E) 1 := hc a ⟨le_rfl,ha.le⟩
    rw [J.agree H hσ hΓ isPreconnected_Icc ⟨ha.le,le_rfl⟩ hu hc a ⟨le_rfl,ha.le⟩,
      mem_closedBall,dist_zero_right] at hA
    exact not_le_of_gt h₁ hA
  have hforw : ∃ t : ℝ, 0 < t ∧ 1 < ‖(ψ (t,z)).1‖ := by
    by_contra! h
    have hc : ∀ t ∈ Icc 0 b, (ψ (t,z)).1 ∈ closedBall (0:E) 1 := by
      intro t ht
      rcases ht.1.eq_or_lt with he|he
      · rw [← he,J.init]
        exact hz
      · rw [mem_closedBall,dist_zero_right]
        exact h t he
    have hB : (ψ (b,z)).1 ∈ closedBall (0:E) 1 := hc b ⟨hb.le,le_rfl⟩
    rw [J.agree H hσ hΓ isPreconnected_Icc ⟨le_rfl,hb.le⟩ hu hc b ⟨hb.le,le_rfl⟩,
      mem_closedBall,dist_zero_right] at hB
    exact not_le_of_gt h₂ hB
  obtain ⟨l,hl,hl'⟩ := hback
  obtain ⟨r,hr,hr'⟩ := hforw
  exact ⟨l,r,hl,hr,hl',hr'⟩

theorem GlobalFlow.zero (H : GlobalFlow g φ) (J : GlobalFlow g ψ)
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    {f : E → Tensor E} (hf : ZeroData φ f) : ZeroData ψ f := by
  intro z hz hu a b h
  have le := (h.1.trans h.2.1).le
  have ha := J.agree H hσ hΓ isPreconnected_Icc ⟨h.1.le,h.2.1.le⟩ hu h.closed
  have sp : Span φ z a b := by
    refine ⟨h.1,h.2.1,?_,?_,?_⟩
    · rw [← ha a ⟨le_rfl,le⟩]
      exact h.2.2.1
    · rw [← ha b ⟨le,le_rfl⟩]
      exact h.2.2.2.1
    · intro t ht
      rw [← ha t (Ioo_subset_Icc_self ht)]
      exact h.2.2.2.2 t ht
  refine Eq.trans (intervalIntegral.integral_congr ?_) (hf z hz hu a b sp)
  intro t ht
  rw [uIcc_of_le le] at ht
  dsimp only
  rw [ha t ht]


end
end OnePatch.Physical.Geometry.Contour.RayBall
