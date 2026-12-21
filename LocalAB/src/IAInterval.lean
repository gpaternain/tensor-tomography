import IAFlow

namespace OnePatch.Physical.Geometry.Contour

open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Metric Glancing RayBall
variable {p : Vel E} {g : Frame E}
    {φ : ℝ × (E × E) → E × E} {ρ : E → ℝ} {R : ℝ}

omit [InnerProductSpace ℝ E] in
theorem trim_interval {a b : ℝ} {K : Set E} (hK : IsClosed K) (c : ℝ → E)
    (hc : Continuous c) (h₀ : c 0 ∈ K) (ha : a < 0) (hb : 0 < b)
    (h₁ : c a ∉ K) (h₂ : c b ∉ K) :
    ∃ s t, Icc s t ⊆ Ioo a b ∧ c s ∉ K ∧ c t ∉ K ∧
      ∀ r ∈ Ioo a b, c r ∈ K → r ∈ Icc s t := by
  let A := Icc a b ∩ c ⁻¹' K
  have hn : A.Nonempty := ⟨0,⟨ha.le,hb.le⟩,h₀⟩
  have hk : IsCompact A := isCompact_Icc.inter_right (hK.preimage hc)
  obtain ⟨x,hx,hxmin⟩ := hk.exists_isLeast hn
  obtain ⟨y,hy,hymax⟩ := hk.exists_isGreatest hn
  have hax := hx.1.1.lt_of_ne (fun e => h₁ (e.symm ▸ (show c x ∈ K from hx.2)))
  have hyb := hy.1.2.lt_of_ne (fun e => h₂ (e ▸ (show c y ∈ K from hy.2)))
  obtain ⟨s,has,hsx⟩ := exists_between hax
  obtain ⟨t,hyt,htb⟩ := exists_between hyb
  have hxy : x ≤ y := hxmin hy
  refine ⟨s,t,fun _ hr => ⟨has.trans_le hr.1,lt_of_le_of_lt hr.2 htb⟩,?_,?_,?_⟩
  · exact fun h => (not_le_of_gt hsx) (hxmin ⟨⟨has.le,by linarith⟩,h⟩)
  · exact fun h => (not_le_of_gt hyt) (hymax ⟨⟨by linarith,htb.le⟩,h⟩)
  · intro r hr hr'
    have h : r ∈ A := ⟨Ioo_subset_Icc_self hr,hr'⟩
    exact ⟨hsx.le.trans (hxmin h),(hymax h).trans hyt.le⟩

theorem UnitEvolution.meet (h : UnitEvolution g φ ρ) {z w : E × E}
    (hz : ρ z.1 < 0) (hv : ‖z.2‖ = 1) (hw : ρ w.1 < 0) (hu : ‖w.2‖ = 1)
    (he : entry φ ρ z = entry φ ρ w) :
    ∃ t ∈ Ioo (times φ ρ z).1 (times φ ρ z).2, φ (t,z) = w := by
  have hs := (h.time z hz hv).span
  have ht := (h.time w hw hu).span
  let t := (times φ ρ z).1 - (times φ ρ w).1
  have he' : φ (t,z) = w := by
    unfold t
    rw [sub_eq_add_neg,← h.law,show φ ((times φ ρ z).1,z) = φ ((times φ ρ w).1,w) from he,
      h.law,add_neg_cancel,h.init]
  refine ⟨t,⟨by dsimp [t]; linarith [ht.1],?_⟩,he'⟩
  by_contra! bad
  let b := (times φ ρ z).2
  have hi : b - t ∈ Ioo (times φ ρ w).1 (times φ ρ w).2 := by
    dsimp [b,t] at *
    constructor <;> linarith [hs.1,hs.2.1,ht.1,ht.2.1]
  have hh := ht.2.2.2.2 _ hi
  rw [← he',h.law,add_sub_cancel] at hh
  exact (ne_of_lt hh) hs.2.2.2.1

end
end OnePatch.Physical.Geometry.Contour
