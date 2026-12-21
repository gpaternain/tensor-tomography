import IAFlow
import IVAtlas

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

open Topology
variable {q₀ : Vel E × Vel E}

def encodeRay (R : ℝ) (z : E × E) : E × E := (R⁻¹ • z.1,z.2)
def decodeRay (R : ℝ) (z : E × E) : E × E := (R • z.1,z.2)

omit [InnerProductSpace ℝ E] in
theorem pair_inducing : IsInducing (rayPair (q₀ := q₀)) :=
  (IsInducing.subtypeVal.prodMap IsInducing.subtypeVal).comp IsInducing.subtypeVal

theorem outward (g : Frame E) (ρ : E → ℝ) (R : ℝ) (v : Vel E) :
    ∃ q : Vel E × Vel E, 0 ≤ along g ρ (R • q.1.val,q.2.val) := by
  by_cases h : 0 ≤ along g ρ (R • v.val,v.val)
  · exact ⟨(v,v),h⟩
  · refine ⟨(v,rayPole v),?_⟩
    simpa [rayPole,along] using (show along g ρ (R • v.val,v.val) ≤ 0 from le_of_not_ge h)

/-- A larger open region with round boundary and one unused outward mark. -/
structure Surround (g : Frame E) (φ : ℝ × (E × E) → E × E) (ρ : E → ℝ)
    (R : ℝ) (q₀ : Vel E × Vel E) : Prop extends UnitEvolution g φ ρ where
  nc : NoConjugate φ ρ
  continuous : Continuous ρ
  positive : 0 < R
  round : ∀ x, ρ x = 0 → ‖x‖ = R
  unused : 0 ≤ along g ρ (R • q₀.1.val,q₀.2.val)

private theorem rayOccupied (q₀ : Vel E × Vel E) : Nonempty (RaySpace q₀) := by
  refine ⟨⟨(q₀.1,rayPole q₀.2),fun e => ?_⟩⟩
  have hn : q₀.2.val ≠ (rayPole q₀.2).val := rayPole_avoid (by simp [real_inner_self_eq_norm_sq])
  exact hn (congrArg (fun q : Vel E × Vel E => q.2.val) e.symm)

def rayLabel (φ : ℝ × (E × E) → E × E) (ρ : E → ℝ) (R : ℝ)
    (q₀ : Vel E × Vel E) (z : E × Vel E) : RaySpace q₀ := by
  classical
  letI := rayOccupied q₀
  exact Function.invFunOn (rayPair (q₀ := q₀)) univ
    (encodeRay R (entry φ ρ (z.1,z.2.val)))

namespace Surround
variable (h : Surround g φ ρ R q₀)
include h

theorem pair {z : E × Vel E} (hz : ρ z.1 < 0) :
    rayPair (rayLabel φ ρ R q₀ z) = encodeRay R (entry φ ρ (z.1,z.2.val)) := by
  let u := entry φ ρ (z.1,z.2.val)
  have ht := h.time (z.1,z.2.val) hz z.2.property
  have hx : ‖u.1‖ = R := h.round _ ht.span.2.2.1
  have hv : ‖u.2‖ = 1 := (h.speed _ (z.1,z.2.val)).trans z.2.property
  let x : Vel E := ⟨R⁻¹ • u.1,by rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos h.positive,hx,inv_mul_cancel₀ h.positive.ne']⟩
  let v : Vel E := ⟨u.2,hv⟩
  have hn : (x,v) ≠ q₀ := by
    intro he
    have hh := h.unused
    rw [← he] at hh
    change 0 ≤ along g ρ (R • R⁻¹ • u.1,u.2) at hh
    rw [smul_inv_smul₀ h.positive.ne',Prod.mk.eta] at hh
    exact not_le_of_gt ht.inward hh
  let q : RaySpace q₀ := ⟨(x,v),hn⟩
  letI := rayOccupied q₀
  exact Function.invFunOn_eq (f := rayPair) (s := univ) ⟨q,mem_univ _,rfl⟩

theorem decode {z : E × Vel E} (hz : ρ z.1 < 0) :
    decodeRay R (rayPair (rayLabel φ ρ R q₀ z)) = entry φ ρ (z.1,z.2.val) := by
  rw [h.pair hz]
  simp [decodeRay,encodeRay,smul_inv_smul₀ h.positive.ne']

theorem cont {z : E × Vel E} (hz : ρ z.1 < 0) :
    ContinuousAt (rayLabel φ ρ R q₀) z := by
  apply (pair_inducing.tendsto_nhds_iff).mpr
  have hs := (h.time (z.1,z.2.val) hz z.2.property).enter
  have hh : ContinuousAt (fun u : E × Vel E => (u.1,u.2.val)) z :=
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt
  have hc : Continuous (encodeRay (E := E) R) :=
    (continuous_const.smul continuous_fst).prodMk continuous_snd
  rw [h.pair hz]
  apply (hc.continuousAt.comp (hs.continuousAt.comp (f := fun u : E × Vel E => (u.1,u.2.val)) hh)).tendsto.congr'
  filter_upwards [(h.continuous.comp (continuous_fst (Y := Vel E))).continuousAt.eventually
    (gt_mem_nhds hz)] with y hy
  exact (h.pair (z := y) hy).symm

end Surround

end
end OnePatch.Physical.Geometry.Contour
