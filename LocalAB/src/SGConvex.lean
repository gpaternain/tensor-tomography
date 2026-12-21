import SGStrict
import SGTimes
import SBDefining

namespace OnePatch.Physical.Geometry.Contour.Glancing
open Set Filter Topology Function
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6800

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

open OnePatch.Boundary OnePatch.RankTwo OnePatch.Ray OnePatch.Geometry
variable {V Q : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {O : Set V} {γ : Ray.Family V Q} {R : ℝ} {ρ : V → ℝ} {g : RankTwo.Frame V}


theorem StrictBoundary.rim_iff (hd : StrictBoundary g ρ O) (x : V) :
    x ∈ BoundaryJet.rim O ↔ ρ x = 0 := by
  have ho : IsOpen O := by
    rw [show O = ρ ⁻¹' Iio (0:ℝ) from Set.ext hd.2.1]
    exact isOpen_Iio.preimage hd.1.continuous
  constructor
  · intro hx
    refine le_antisymm ((hd.2.2.1 x).mp hx.1) (not_lt.mp ?_)
    intro h
    exact hx.2 (mem_of_superset (ho.mem_nhds ((hd.2.1 x).mpr h)) subset_closure)
  · intro hx
    refine ⟨(hd.2.2.1 x).mpr hx.le,?_⟩
    intro hc
    have hmax : IsLocalMax ρ x := by
      filter_upwards [hc] with y hy
      exact ((hd.2.2.1 y).mp hy).trans hx.ge
    exact hd.2.2.2.1 x hx hmax.fderiv_eq_zero

theorem StrictBoundary.defining (hd : StrictBoundary g ρ O) : BoundaryJet.Defining O := by
  intro x hx
  exact ⟨ρ,hd.1.contDiffAt,hd.2.2.2.1 x ((hd.rim_iff x).mp hx),
    Eventually.of_forall hd.rim_iff⟩

theorem boxes_of_flow [FiniteDimensional ℝ V] (hd : StrictBoundary g ρ O)
    (he : ∀ x ∈ γ.bd, ρ x = 0)
    (length : ∀ q, γ.len q ≤ R)
    (hpaths : ∀ q, ∀ t ∈ Icc 0 (γ.len q), (γ.path q t).1 ∈ closure O)
    (hσ : ContDiff ℝ ∞ g.σ)
    {φ : ℝ × (V × V) → V × V} (hφ : ContDiff ℝ ∞ φ)
    (hc : ∀ q, ∀ t ∈ Icc 0 (γ.len q), ∀ s ∈ Icc (-t) (γ.len q - t),
      φ (s,rayPoint γ q t) = rayPoint γ q (s+t))
    (hnorm : ∀ s z, ‖(φ (s,z)).2‖ = ‖z.2‖)
    (ode : ∀ s z, (φ (s,z)).1 ∈ closure O → ‖(φ (s,z)).2‖ = 1 →
      ∀ᶠ r in 𝓝 s, HasDerivAt (fun t => φ (t,z)) (geodesicField g (φ (r,z))) r) :
    Boxes γ O := by
  let B := fun z => ρ (φ z).1
  have hs : ContDiff ℝ ∞ B := hd.1.comp hφ.fst
  have ends (q : Q) (t : ℝ) (ht : t ∈ Icc 0 (γ.len q)) :
      ∃ c, Critical B (rayPoint γ q t) (-t,γ.len q - t,c) := by
    have ha := neg_nonpos.mpr ht.1
    have hb := sub_nonneg.mpr ht.2
    have hab : -t < γ.len q - t := by linarith [γ.pos q]
    refine critical_of_interval hs ha hb hab ?_ ?_ ?_
    · dsimp only [B]
      rw [hc q t ht _ ⟨le_rfl,hab.le⟩,neg_add_cancel]
      exact he _ (γ.start q)
    · dsimp only [B]
      rw [hc q t ht _ ⟨hab.le,le_rfl⟩,sub_add_cancel]
      exact he _ (γ.finish q)
    · intro s h
      dsimp only [B]
      rw [hc q t ht _ h]
      exact (hd.2.2.1 _).mp (hpaths q _ ⟨by linarith [h.1],by linarith [h.2]⟩)
  intro x _ v
  have hn (t : ℝ) : ‖(φ (t,(x,v.val))).2‖ = 1 := (hnorm _ _).trans v.property
  have hz : StrictZeros B (x,v.val) :=
    strict_zeros hd hσ hφ hn (fun t h => ode t _ h (hn t))
  refine ⟨φ,hφ,?_⟩
  rcases paired_times hs hz R with ⟨d,hd',hs'⟩ | ⟨r,θ,h₀,hr,hθ,hs'⟩
  · left
    refine ⟨d,?_⟩
    filter_upwards [hs'] with z h
    refine ⟨hd'.contDiffAt,?_⟩
    intro q t ht hq
    subst z
    have heq := h (-t) (γ.len q - t) (neg_le_neg (ht.2.trans (length q)))
      ((sub_le_self _ ht.1).trans (length q)) (by linarith [γ.pos q]) (ends q t ht)
    refine ⟨Or.inl heq,?_⟩
    rw [heq,uIcc_comm,uIcc_of_le (neg_nonpos.mpr ht.1)]
    intro s hst
    exact hc q t ht s ⟨hst.1,hst.2.trans (sub_nonneg.mpr ht.2)⟩
  · right
    refine ⟨r,θ,h₀,hθ,?_⟩
    filter_upwards [hs'] with z h
    refine ⟨hr.contDiffAt,?_⟩
    intro q t ht hq
    subst z
    obtain ⟨h₁,h₂,h₃⟩ := h (-t) (γ.len q - t) (neg_le_neg (ht.2.trans (length q)))
      ((sub_le_self _ ht.1).trans (length q)) (by linarith [γ.pos q]) (ends q t ht)
    exact ⟨h₁,h₂,h₃,hc q t ht⟩

end
end OnePatch.Physical.Geometry.Contour.Glancing
