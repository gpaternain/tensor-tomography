import ICSurround
import IVSpaceTopology

/-! The punctured product of velocity spheres and the choice of an exterior label. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem vel_connectedN (dim : 2 ≤ Module.finrank ℝ E) : PreconnectedSpace (Vel E) := by
  have h : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < Module.finrank ℝ E from dim)
  apply isPreconnected_iff_preconnectedSpace.mp
  have he : {v : E | ‖v‖ = 1} = Metric.sphere (0:E) 1 :=
    Set.ext fun x => by simp [Metric.mem_sphere]
  change IsPreconnected {v : E | ‖v‖ = 1}
  rw [he]
  exact isPreconnected_sphere h _ _

omit [FiniteDimensional ℝ E] in
private theorem vel_otherN (v : Vel E) :
    ∃ w : Vel E, w ≠ v := by
  exact ⟨rayPole v, fun h => rayPole_avoid (v := v) (w := v)
    (by simp [real_inner_self_eq_norm_sq]) (congrArg Subtype.val h.symm)⟩

/-- Two coordinate slices in the punctured product join an arbitrary
pair of directions to a common pair of reference directions. -/
theorem raySpace_connectedN (dim : 2 ≤ Module.finrank ℝ E) (q₀ : Vel E × Vel E) :
    PreconnectedSpace (RaySpace q₀) := by
  letI := vel_connectedN dim
  obtain ⟨a,ha⟩ := vel_otherN q₀.1
  obtain ⟨b,hb⟩ := vel_otherN q₀.2
  let V := fun a : Vel E => range (fun b : Vel E => (a,b))
  let H := fun b : Vel E => range (fun a : Vel E => (a,b))
  have vc (a : Vel E) : IsPreconnected (V a) :=
    isPreconnected_range (continuous_const.prodMk continuous_id)
  have hc (b : Vel E) : IsPreconnected (H b) :=
    isPreconnected_range (continuous_id.prodMk continuous_const)
  have vs (x : Vel E) (hx : x ≠ q₀.1) : V x ⊆ {q | q ≠ q₀} := by
    rintro _ ⟨y,rfl⟩ h
    exact hx (congrArg Prod.fst h)
  have hs (y : Vel E) (hy : y ≠ q₀.2) : H y ⊆ {q | q ≠ q₀} := by
    rintro _ ⟨x,rfl⟩ h
    exact hy (congrArg Prod.snd h)
  apply isPreconnected_iff_preconnectedSpace.mp
  apply isPreconnected_of_forall (a,b)
  rintro ⟨x,y⟩ h
  by_cases hx : x = q₀.1
  · have hy : y ≠ q₀.2 := fun he => h (Prod.ext hx he)
    exact ⟨V a ∪ H y,union_subset (vs a ha) (hs y hy),Or.inl ⟨b,rfl⟩,Or.inr ⟨x,rfl⟩,
      IsPreconnected.union (a,y) ⟨y,rfl⟩ ⟨a,rfl⟩ (vc a) (hc y)⟩
  · exact ⟨H b ∪ V x,union_subset (hs b hb) (vs x hx), Or.inl ⟨a,rfl⟩,Or.inr ⟨y,rfl⟩,
      IsPreconnected.union (x,b) ⟨x,rfl⟩ ⟨b,rfl⟩ (hc b) (vc x)⟩

theorem raySpace_noncompactN (dim : 2 ≤ Module.finrank ℝ E) (q₀ : Vel E × Vel E) :
    NoncompactSpace (RaySpace q₀) := by
  letI := vel_connectedN dim
  obtain ⟨a,ha⟩ := vel_otherN q₀.1
  constructor
  intro h
  have hK : IsCompact {q : Vel E × Vel E | q ≠ q₀} := by
    have hm := h.image (continuous_subtype_val (p := fun q => q ≠ q₀))
    rw [image_univ,Subtype.range_val] at hm
    exact hm
  have hcl : IsClopen {q : Vel E × Vel E | q ≠ q₀} :=
    ⟨hK.isClosed,isOpen_ne_fun continuous_id continuous_const⟩
  have hu := hcl.eq_univ ⟨(a,q₀.2),fun h => ha (congrArg Prod.fst h)⟩
  have hp : q₀ ∈ {q : Vel E × Vel E | q ≠ q₀} := hu.symm ▸ mem_univ _
  exact hp rfl

end
end OnePatch.Physical.Geometry.Contour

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
theorem surround_existsN [FiniteDimensional ℝ E]
    (dim : 0 < Module.finrank ℝ E) (hg : GlobalFlow g φ) (he : Escapes φ)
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
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp dim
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
