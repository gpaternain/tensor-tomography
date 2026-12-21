import IATransverse
import IAChords
import IAMotion
import IAPole
import IVTarget

namespace OnePatch.Physical.Geometry.Contour

open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 8200000
set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 6400

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Metric Glancing RayBall
variable [Fact (Module.finrank ℝ E = 2 + 1)] {p : Vel E} {g : Frame E}
    {φ : ℝ × (E × E) → E × E} {ρ : E → ℝ} {R : ℝ}

variable {q₀ : Vel E × Vel E} {d : RaySpace q₀} {z : E × Angles} {s : ℝ}

namespace Surround
variable (h : Surround g φ ρ R q₀)
include h

theorem coordinates [FiniteDimensional ℝ E] {K : Set E}
    (hK : IsCompact K) (hsub : closedBall (0:E) 1 ⊆ interior K)
    (hi : ∀ x ∈ K, ρ x < 0) (skew : ∀ x v, ⟪v,g.Γ x v v⟫ = 0) :
    HasCoordinates g := by
  refine ⟨K,q₀,rayLabel φ ρ R q₀,hK,hsub,
    fun x hx => (h.cont (z := x) (hi _ hx.1)).continuousWithinAt,?_⟩
  rintro d _ ⟨x,hx,rfl⟩ hd
  let y := (x.1,x.2.val)
  have hy : ρ y.1 < 0 := hi _ hx.1
  have hv : ‖y.2‖ = 1 := x.2.property
  have ht := (h.time y hy hv).span
  have hc : ContDiff ℝ ∞ (fun t => φ (t,y)) := h.smooth.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨p,hn⟩ := missing_pole (Fact.out (p := Module.finrank ℝ E = 2 + 1))
    (fun t => (φ (t,y)).2) hc.snd
  obtain ⟨a,b,hab,ha,hb,hall⟩ := trim_interval hK.isClosed (fun t => (φ (t,y)).1)
    hc.continuous.fst (by change (φ (0,y)).1 ∈ K; rw [h.init]; exact hx.1) ht.1 ht.2.1
    (fun h' => (hi _ h').ne ht.2.2.1) (fun h' => (hi _ h').ne ht.2.2.2.1)
  let c := fun t => readPhase p (φ (t,y))
  have labels : ∀ t ∈ Icc a b, rayKey φ ρ R q₀ p (c t) = rayLabel φ ρ R q₀ x :=
    fun t h' => h.constant (x := x) hy (hab h') (hn t)
  have good (t : ℝ) (h' : t ∈ Ioo a b) : Good φ ρ R p d (c t) := by
    refine ⟨ht.2.2.2.2 t (hab (Ioo_subset_Icc_self h')),?_⟩
    rw [labels t (Ioo_subset_Icc_self h')]
    exact hd
  refine ⟨angularChart p,⟨⟨a,b,c,motion p g,clock φ ρ p,
    fun z => (motion_components p g skew z).1,fun z => (motion_components p g skew z).2,
    ?_,ha,hb,fun t h' => h.read_velocity hv (ht.2.2.2.2 t (hab h')) (hn t),labels,
    fun t h' => h.key_cont p (good t h').1,
    fun t h' => (h.near (good t h')).mono fun _ hh => h.regular hh,
    fun t h' => h.nonsingular (good t h'),
    fun t h' => (h.near (good t h')).mono fun _ hh => h.straight hh,?_⟩⟩⟩
  · intro w hw he
    obtain ⟨t,hti,he'⟩ := h.cover (x := x) (y := w) hy (hi _ hw.1) he hn
    exact ⟨t,hall t hti (by rw [← he'] at hw; exact hw.1),he'⟩
  · intro t ht' u hu hne v w hev
    have ht₁ := hab (Ioo_subset_Icc_self ht')
    have hu₁ := hab (Ioo_subset_Icc_self hu)
    rcases lt_or_gt_of_ne hne with htu|hut
    · exact h.transverse hy hv hn ht₁ hu₁ (good t ht') (good u hu) htu v w hev
    · exact (h.transverse hy hv hn hu₁ ht₁ (good u hu) (good t ht') hut w v hev.symm).symm

end Surround

end
end OnePatch.Physical.Geometry.Contour
