import IVSpaceTopology
import IAStereo

/-! Product stereographic charts on the punctured pair of spheres. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400


variable {E : Type} [NormedAddCommGroup E]
    {q₀ : Vel E × Vel E}

def rayPole (v : Vel E) : Vel E := ⟨-v.val, by rw [norm_neg,v.property]⟩

def rayPair (q : RaySpace q₀) : E × E := (q.1.1.val,q.1.2.val)

theorem rayPair_continuous : Continuous (rayPair (q₀ := q₀)) :=
  (continuous_subtype_val.comp continuous_subtype_val.fst).prodMk
    (continuous_subtype_val.comp continuous_subtype_val.snd)

theorem rayPair_injective : Injective (rayPair (q₀ := q₀)) := by
  intro p q h
  exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))

variable [InnerProductSpace ℝ E]

def rayBlock (p : RaySpace q₀) : Set (RaySpace q₀) :=
  {q | 0 ≤ ⟪p.1.1.val,q.1.1.val⟫ ∧ 0 ≤ ⟪p.1.2.val,q.1.2.val⟫}

theorem rayBlock_closed (p : RaySpace q₀) : IsClosed (rayBlock p) := by
  have h := rayPair_continuous (q₀ := q₀)
  have ha : Continuous (fun q => ⟪p.1.1.val,(rayPair q).1⟫) := continuous_const.inner h.fst
  have hb : Continuous (fun q => ⟪p.1.2.val,(rayPair q).2⟫) := continuous_const.inner h.snd
  exact (isClosed_le (continuous_const (y := (0:ℝ))) ha).inter
    (isClosed_le (continuous_const (y := (0:ℝ))) hb)

theorem rayBlock_inside (p : RaySpace q₀) : rayBlock p ∈ 𝓝 p := by
  have h := rayPair_continuous (q₀ := q₀)
  have hx : 0 < ⟪p.1.1.val,(rayPair p).1⟫ := by
    simp [rayPair,real_inner_self_eq_norm_sq,p.1.1.property]
  have hy : 0 < ⟪p.1.2.val,(rayPair p).2⟫ := by
    simp [rayPair,real_inner_self_eq_norm_sq,p.1.2.property]
  have ha : ContinuousAt (fun q => ⟪p.1.1.val,(rayPair q).1⟫) p :=
    (continuous_const.inner h.fst).continuousAt
  have hb : ContinuousAt (fun q => ⟪p.1.2.val,(rayPair q).2⟫) p :=
    (continuous_const.inner h.snd).continuousAt
  filter_upwards [ha.eventually (lt_mem_nhds hx),hb.eventually (lt_mem_nhds hy)] with q h₁ h₂
  exact ⟨h₁.le,h₂.le⟩

theorem rayPole_avoid {v w : Vel E} (h : 0 ≤ ⟪v.val,w.val⟫) : w.val ≠ (rayPole v).val := by
  intro he
  rw [he] at h
  norm_num [rayPole,inner_neg_right,real_inner_self_eq_norm_sq,v.property] at h

variable [Fact (Module.finrank ℝ E = 2 + 1)] (p : RaySpace q₀)

abbrev Four := EuclideanSpace ℝ (Fin 4)

def combineAngles : (Angles × Angles) ≃L[ℝ] Four :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Angles,Four,Module.finrank_prod])

def rayRead (z : E × E) : Four :=
  combineAngles (anglesFrom (rayPole p.1.1) z.1, anglesFrom (rayPole p.1.2) z.2)

def rayWrite (b : Four) : E × E :=
  let a := combineAngles.symm b
  ((anglesTo (rayPole p.1.1) a.1).val,(anglesTo (rayPole p.1.2) a.2).val)

theorem rayWrite_smooth : ContDiff ℝ ∞ (rayWrite p) :=
  ((((angles_analytic (rayPole p.1.1)).of_le (by simp : (∞ : WithTop ℕ∞) ≤ ω)).comp
    contDiff_fst).prodMk
    (((angles_analytic (rayPole p.1.2)).of_le (by simp : (∞ : WithTop ℕ∞) ≤ ω)).comp
      contDiff_snd)).comp combineAngles.symm.contDiff

theorem rayRead_write (a : Four) : rayRead p (rayWrite p a) = a := by
  unfold rayRead rayWrite
  simp [angles_left]

theorem rayRead_at (q : RaySpace q₀) (hq : q ∈ rayBlock p) :
    ContDiffAt ℝ ∞ (rayRead p) (rayPair q) := by
  refine combineAngles.contDiff.contDiffAt.comp (rayPair q) (f := fun z : E × E =>
    (anglesFrom (rayPole p.1.1) z.1, anglesFrom (rayPole p.1.2) z.2)) ?_
  exact ((angles_smooth (rayPole p.1.1) q.1.1.property (rayPole_avoid hq.1)).comp
    (rayPair q) contDiffAt_fst).prodMk
    ((angles_smooth (rayPole p.1.2) q.1.2.property (rayPole_avoid hq.2)).comp
      (rayPair q) contDiffAt_snd)

theorem rayPair_recover (q : RaySpace q₀) (hq : q ∈ rayBlock p) :
    rayWrite p (rayRead p (rayPair q)) = rayPair q := by
  unfold rayWrite rayRead
  rw [combineAngles.symm_apply_apply]
  exact Prod.ext (angles_right _ q.1.1.property (rayPole_avoid hq.1))
    (angles_right _ q.1.2.property (rayPole_avoid hq.2))

def rayAtlas : OnePatch.Atlas.Patch (RaySpace q₀) Four p where
  coord := rayRead p ∘ rayPair
  block := rayBlock p
  closed := rayBlock_closed p
  inside := rayBlock_inside p
  cont := fun q hq => ((rayRead_at p q hq).continuousAt.comp
    rayPair_continuous.continuousAt).continuousWithinAt
  inj := by
    intro q hq r hr he
    apply rayPair_injective
    exact (rayPair_recover p q hq).symm.trans
      ((congrArg (rayWrite p) he).trans (rayPair_recover p r hr))

theorem rayRead_apply (q : RaySpace q₀) :
    (rayAtlas p).coord q = rayRead p (q.1.1.val,q.1.2.val) := rfl

theorem rayRead_smooth (q : RaySpace q₀) (hq : q ∈ (rayAtlas p).block) :
    ContDiffAt ℝ ∞ (rayRead p) (q.1.1.val,q.1.2.val) :=
  rayRead_at p q hq

theorem rayWrite_read (q : RaySpace q₀) (hq : q ∈ (rayAtlas p).block) :
    rayWrite p ((rayAtlas p).coord q) = (q.1.1.val,q.1.2.val) :=
  rayPair_recover p q hq

end
end OnePatch.Physical.Geometry.Contour

