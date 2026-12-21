import ContactBase
import ContactBaseAxes
import ChordAssembly
import Alternative

/-! The support function itself is the first coordinate. Tangency and
a nonsingular local frame suffice for projective normalization. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace ContactChart

/-- Only velocities are reordered. -/
def reorder (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] :
    Space Z ≃L[ℝ] Velocity Z where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The coordinate velocity map. -/
def frameMap (χ : E → Space Z) (σ : E → E →L[ℝ] E) (x : E) :
    E →L[ℝ] Velocity Z :=
  (reorder Z : Space Z →L[ℝ] Velocity Z).comp ((fderiv ℝ χ x).comp (σ x))

variable [FiniteDimensional ℝ E]

/-- The given local base chart may be nonlinear in all variables.
Its inverse and the full projective chart are constructed here. -/
def ofCoordinates (c : VelocityChart E V) (p : E × V) (s : E → ℝ)
    (σ : E → E →L[ℝ] E) (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ σ x)
    (hi : (σ p.1).IsInvertible) (χ : E → Space Z) (A : E ≃L[ℝ] Space Z)
    (hχ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ χ x) (hz : χ p.1 = 0)
    (hd : HasFDerivAt χ (A : E →L[ℝ] Space Z) p.1) (hl : ∀ x, (χ x).1 = s x)
    (ha : A (σ p.1 (c.θ p.2).val) = (0,1,0)) : ContactChart Z c.ev p s := by
  have h := hχ.self_of_nhds.hasStrictFDerivAt' hd (by simp)
  let base := h.localInverse χ A p.1
  have ht : Tendsto base (𝓝 0) (𝓝 p.1) := by
    rw [← hz]
    exact h.localInverse_tendsto
  refine ofLinear c p s χ base (frameMap χ σ) hχ hz ht ?_ h.eventually_left_inverse ?_ ?_ ?_
  · rw [← hz]
    filter_upwards [h.eventually_right_inverse] with y hy
    rw [← hl]
    exact congrArg Prod.fst hy
  · filter_upwards [hχ,hσ] with x hx hy
    have hf : ContDiffAt ℝ ∞ (fderiv ℝ χ) x := hx.fderiv_right (by simp)
    exact (contDiffAt_const (c := (reorder Z : Space Z →L[ℝ] Velocity Z))).clm_comp
      (hf.clm_comp hy)
  · rw [frameMap,hd.fderiv]
    exact ContinuousLinearMap.isInvertible_equiv.comp
      (ContinuousLinearMap.isInvertible_equiv.comp hi)
  · simp only [frameMap,hd.fderiv,ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe,ha]
    rfl

/-- These formulas identify the constructed chart with the base and
velocity coordinates used by the geodesic field. -/
structure Adapted (c : VelocityChart E V) (p : E × V) (s : E → ℝ)
    (σ : E → E →L[ℝ] E) (C : ContactChart Z c.ev p s) : Prop where
  center : C.χ p.1 = 0
  first : ∀ x, (C.χ x).1 = s x
  right : ∀ᶠ y in 𝓝 0, C.χ (C.base y) = y
  frame : ∀ x, C.v x = frameMap C.χ σ x.1 (c.θ x.2).val
  axis : C.v p = (1,0)
  slope : ∀ y, C.dir y = c.radial (liftSlope (frameMap C.χ σ) C.base y)
  factor : ∀ y, C.scale y = ‖liftSlope (frameMap C.χ σ) C.base y‖
  pullback : ∀ x b, C.pull x b = b.comp (frameMap C.χ σ x)

variable [FiniteDimensional ℝ Z]

/-- Tail coordinates may be chosen linearly in a given normal chart. -/
theorem exists_of_tangent (c : VelocityChart E V) (p : E × V) (s : E → ℝ)
    (σ : E → E →L[ℝ] E) (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ σ x)
    (hi : (σ p.1).IsInvertible)
    (dim : Module.finrank ℝ E = 2 + Module.finrank ℝ Z)
    (hs : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ s x) (hz : s p.1 = 0)
    (hn : fderiv ℝ s p.1 ≠ 0) (ht : fderiv ℝ s p.1 (σ p.1 (c.θ p.2).val) = 0) :
    ∃ C : ContactChart Z c.ev p s, Adapted c p s σ C := by
  have hv : σ p.1 (c.θ p.2).val ≠ 0 := by
    obtain ⟨e,he⟩ := hi
    rw [← he,ContinuousLinearEquiv.coe_coe]
    exact (map_ne_zero_iff e e.injective).mpr
      (norm_ne_zero_iff.mp ((c.θ p.2).property.trans_ne one_ne_zero))
  obtain ⟨A,hA,ha⟩ := exists_axes dim hn hv ht
  let B := (ContinuousLinearMap.snd ℝ ℝ (ℝ × Z)).comp (A : E →L[ℝ] Space Z)
  let χ := fun x => (s x,B x - B p.1)
  have hχ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ χ x := by
    filter_upwards [hs] with x hx
    exact hx.prodMk (B.contDiff.contDiffAt.sub contDiffAt_const)
  have h0 : χ p.1 = 0 := by simp [χ,hz]
  have hd : HasFDerivAt χ (A : E →L[ℝ] Space Z) p.1 := by
    have he : (A : E →L[ℝ] Space Z) = (fderiv ℝ s p.1).prod B :=
      ContinuousLinearMap.ext fun x => Prod.ext (hA x) rfl
    rw [he]
    exact (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.prodMk
      (B.hasFDerivAt.sub_const _)
  let C := ofCoordinates c p s σ hσ hi χ A hχ h0 hd (fun _ => rfl) ha
  refine ⟨C,h0,fun _ => rfl,?_,fun _ => rfl,?_,fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  · rw [← h0]
    exact (hχ.self_of_nhds.hasStrictFDerivAt' hd (by simp)).eventually_right_inverse
  · change frameMap χ σ p.1 (c.θ p.2).val = (1,0)
    simp only [frameMap,hd.fderiv,ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe,ha]
    rfl

end ContactChart

variable {G H : Type} [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]
    {w₀ : E × Vel E → ℝ} {κ₀ : E × Vel E → G} {p q : G}
    {a : Atlas.Patch G H p} {K : Set E} {c : VelocityChart E V}

/-- The support function and marked direction are supplied by OneSided
itself. The only extra geometric input is a smooth nonsingular frame. -/
theorem GeodesicSegment.exists_contact (S : GeodesicSegment K c w₀ κ₀ a q)
    (hk : IsClosed K) (hout : ∀ x ∉ K, ∀ v, w₀ (x,v) = 0)
    (hs : ∀ v, ContDiff ℝ ∞ (fun x => w₀ (x,v)))
    (dim : Module.finrank ℝ E = 2 + Module.finrank ℝ Z)
    {t : ℝ} {A : Set V} {s : E → ℝ} {b : E → Form E}
    (hσ : ∀ᶠ x in 𝓝 (S.path t).1, ContDiffAt ℝ ∞ S.transport.g.σ x)
    (hi : (S.transport.g.σ (S.path t).1).IsInvertible)
    (h : OneSided (S.toChord hk hout hs) t A s b) :
    ∃ C : ContactChart Z c.ev (S.path t) s,
      ContactChart.Adapted c (S.path t) s S.transport.g.σ C := by
  obtain ⟨_,_,h₁,h₂,h₃,h₄,_⟩ := h
  apply ContactChart.exists_of_tangent c _ _ _ hσ hi dim h₁ h₂ h₃
  rw [← S.transport.base]
  exact h₄

end
end OnePatch.Physical.Geometry.Contour
