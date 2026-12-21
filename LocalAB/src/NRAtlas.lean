import IACoordinates

/-!
# Stereographic charts for rays in arbitrary dimension

Use a single velocity chart along each orbit. In dimension at least
three the cone over a smooth curve has smaller dimension than the
ambient space, giving a pole that the orbit avoids. Two independent
charts also give the labels on the punctured product of unit spheres.
-/

namespace OnePatch.Physical.Geometry.Contour

open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A smooth curve of frame velocities admits a common omitted pole.
Otherwise its real cone would fill the ambient space of dimension at least three. -/
theorem missing_poleN [FiniteDimensional ℝ E] (dim : 3 ≤ Module.finrank ℝ E)
    (v : ℝ → E) (hv : ContDiff ℝ ∞ v) :
    ∃ p : Vel E, ∀ t, v t ≠ p.val := by
  let F := fun z : ℝ × ℝ => z.1 • v z.2
  have hs : ContDiff ℝ 1 F :=
    (contDiff_fst.smul (hv.comp contDiff_snd)).of_le (by simp)
  have lt : Module.finrank ℝ (ℝ × ℝ) < Module.finrank ℝ E := by
    rw [Module.finrank_prod,Module.finrank_self]
    omega
  obtain ⟨x,hx⟩ := (hs.dense_compl_range_of_finrank_lt_finrank lt).nonempty
  have hx0 : x ≠ 0 := by
    intro h
    exact hx ⟨(0,0),by simp [F,h]⟩
  let p : Vel E := ⟨‖x‖⁻¹ • x, by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]⟩
  refine ⟨p,fun t ht => hx ⟨(‖x‖,t),?_⟩⟩
  change ‖x‖ • v t = x
  rw [ht]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hx0) x

open Metric

/-- The velocity and ray spaces have respectively n−1 and 2(n−1) coordinates. -/
abbrev AnglesN (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))

abbrev RayDim (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  EuclideanSpace ℝ (Fin (2 * (Module.finrank ℝ E - 1)))

def combineAnglesN (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (AnglesN E × AnglesN E) ≃L[ℝ] RayDim E :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [AnglesN,RayDim,Module.finrank_prod,two_mul])

section

variable [Fact (Module.finrank ℝ E = Module.finrank ℝ E - 1 + 1)] (p : Vel E)

def anglesFromN (v : E) : (AnglesN E) :=
  let e := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ)
    (Module.finrank ℝ E - 1) (ne_zero_of_mem_unit_sphere (sphereUnit.symm p))).repr
  e (stereoToFun p.val v)

def anglesToN (a : (AnglesN E)) : Vel E :=
  sphereUnit ((stereographic' (Module.finrank ℝ E - 1) (sphereUnit.symm p)).symm a)

theorem angles_leftN (a : (AnglesN E)) : anglesFromN p (anglesToN p a).val = a :=
  (stereographic' (Module.finrank ℝ E - 1) (sphereUnit.symm p)).right_inv (by simp)

theorem angles_rightN {v : E} (hv : ‖v‖ = 1) (hne : v ≠ p.val) :
    (anglesToN p (anglesFromN p v)).val = v := by
  let w : sphere (0:E) 1 := ⟨v,mem_sphere_zero_iff_norm.mpr hv⟩
  have he : w ∈ (stereographic' (Module.finrank ℝ E - 1) (sphereUnit.symm p)).source := by
    rw [stereographic'_source]
    exact fun h => hne (congrArg Subtype.val (Set.eq_of_mem_singleton h))
  exact congrArg Subtype.val ((stereographic' (Module.finrank ℝ E - 1) (sphereUnit.symm p)).left_inv he)

theorem angles_avoidN (a : (AnglesN E)) : (anglesToN p a).val ≠ p.val := by
  have h := (stereographic' (Module.finrank ℝ E - 1) (sphereUnit.symm p)).map_target (x := a) (by simp)
  rw [stereographic'_source] at h
  exact fun he => h (show (stereographic' (Module.finrank ℝ E - 1) (sphereUnit.symm p)).symm a = sphereUnit.symm p from
    Subtype.ext he)

theorem angles_openN : IsOpenEmbedding (anglesToN p) := by
  let e := (stereographic' (Module.finrank ℝ E - 1) (sphereUnit.symm p)).symm
  have hU : e.source = univ := stereographic'_target _
  exact sphereUnit.isOpenEmbedding.comp (e.to_isOpenEmbedding hU)

theorem angles_analyticN : ContDiff ℝ ω (fun a => (anglesToN p a).val) := by
  let e := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ)
    (Module.finrank ℝ E - 1) (ne_zero_of_mem_unit_sphere (sphereUnit.symm p))).repr
  exact (contDiff_stereoInvFunAux (v := p.val)).comp
    (((ℝ ∙ p.val)ᗮ.subtypeL).contDiff.comp e.symm.contDiff)

theorem angles_smoothN {v : E} (hv : ‖v‖ = 1) (hne : v ≠ p.val) :
    ContDiffAt ℝ ∞ (anglesFromN p) v := by
  let e := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ)
    (Module.finrank ℝ E - 1) (ne_zero_of_mem_unit_sphere (sphereUnit.symm p))).repr
  have h : innerSL ℝ p.val v ≠ 1 := fun h =>
    hne ((inner_eq_one_iff_of_norm_one p.property hv).mp h).symm
  exact e.contDiff.contDiffAt.comp v (contDiffOn_stereoToFun.contDiffAt
    ((innerSL ℝ p.val).continuous.continuousAt.eventually_ne h))

def angularChartN : VelocityChart E (AnglesN E) where
  θ := anglesToN p
  chart := angles_openN p
  analytic := (angles_analyticN p).analyticOnNhd

end

variable {q₀ : Vel E × Vel E}
variable [Fact (Module.finrank ℝ E = Module.finrank ℝ E - 1 + 1)] (p : RaySpace q₀)

def rayReadN (z : E × E) : (RayDim E) :=
  (combineAnglesN E) (anglesFromN (rayPole p.1.1) z.1, anglesFromN (rayPole p.1.2) z.2)

def rayWriteN (b : (RayDim E)) : E × E :=
  let a := (combineAnglesN E).symm b
  ((anglesToN (rayPole p.1.1) a.1).val,(anglesToN (rayPole p.1.2) a.2).val)

theorem rayWrite_smoothN : ContDiff ℝ ∞ (rayWriteN p) :=
  ((((angles_analyticN (rayPole p.1.1)).of_le (by simp : (∞ : WithTop ℕ∞) ≤ ω)).comp
    contDiff_fst).prodMk
    (((angles_analyticN (rayPole p.1.2)).of_le (by simp : (∞ : WithTop ℕ∞) ≤ ω)).comp
      contDiff_snd)).comp (combineAnglesN E).symm.contDiff

theorem rayRead_writeN (a : (RayDim E)) : rayReadN p (rayWriteN p a) = a := by
  unfold rayReadN rayWriteN
  simp [angles_leftN]

theorem rayRead_atN (q : RaySpace q₀) (hq : q ∈ rayBlock p) :
    ContDiffAt ℝ ∞ (rayReadN p) (rayPair q) := by
  refine (combineAnglesN E).contDiff.contDiffAt.comp (rayPair q) (f := fun z : E × E =>
    (anglesFromN (rayPole p.1.1) z.1, anglesFromN (rayPole p.1.2) z.2)) ?_
  exact ((angles_smoothN (rayPole p.1.1) q.1.1.property (rayPole_avoid hq.1)).comp
    (rayPair q) contDiffAt_fst).prodMk
    ((angles_smoothN (rayPole p.1.2) q.1.2.property (rayPole_avoid hq.2)).comp
      (rayPair q) contDiffAt_snd)

theorem rayPair_recoverN (q : RaySpace q₀) (hq : q ∈ rayBlock p) :
    rayWriteN p (rayReadN p (rayPair q)) = rayPair q := by
  unfold rayWriteN rayReadN
  rw [(combineAnglesN E).symm_apply_apply]
  exact Prod.ext (angles_rightN _ q.1.1.property (rayPole_avoid hq.1))
    (angles_rightN _ q.1.2.property (rayPole_avoid hq.2))

def rayAtlasN : OnePatch.Atlas.Patch (RaySpace q₀) (RayDim E) p where
  coord := rayReadN p ∘ rayPair
  block := rayBlock p
  closed := rayBlock_closed p
  inside := rayBlock_inside p
  cont := fun q hq => ((rayRead_atN p q hq).continuousAt.comp
    rayPair_continuous.continuousAt).continuousWithinAt
  inj := by
    intro q hq r hr he
    apply rayPair_injective
    exact (rayPair_recoverN p q hq).symm.trans
      ((congrArg (rayWriteN p) he).trans (rayPair_recoverN p r hr))

theorem rayRead_applyN (q : RaySpace q₀) :
    (rayAtlasN p).coord q = rayReadN p (q.1.1.val,q.1.2.val) := rfl

theorem rayRead_smoothN (q : RaySpace q₀) (hq : q ∈ (rayAtlasN p).block) :
    ContDiffAt ℝ ∞ (rayReadN p) (q.1.1.val,q.1.2.val) :=
  rayRead_atN p q hq

theorem rayWrite_readN (q : RaySpace q₀) (hq : q ∈ (rayAtlasN p).block) :
    rayWriteN p ((rayAtlasN p).coord q) = (q.1.1.val,q.1.2.val) :=
  rayPair_recoverN p q hq

/-- A continuous ray label over a compact neighborhood of the closed ball
and a smooth choice of coordinates along each marked ray. -/
def HasCoordinatesN (g : Frame E) : Prop :=
  ∃ (K : Set E) (q₀ : Vel E × Vel E) (κ : E × Vel E → RaySpace q₀),
    IsCompact K ∧ closedBall (0:E) 1 ⊆ interior K ∧ ContinuousOn κ (K ×ˢ univ) ∧
    ∀ p, ∀ q ∈ κ '' (K ×ˢ univ), (rayAtlasN p).block ∈ 𝓝 q →
      ∃ c : VelocityChart E (AnglesN E), Nonempty (RayCoordinates K g c κ (rayAtlasN p) q)

end
end OnePatch.Physical.Geometry.Contour
