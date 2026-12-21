import Mathlib.Analysis.NormedSpace.Multilinear.Curry
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-!
# Flatness of the boundary jets

Section 1 of `one_patch_revised.tex`. The fibre polynomial is the
diagonal of an actual continuous multilinear map, including in degree zero.
The division theorem works without symmetry of that representative.
-/

open Filter Set
open scoped Topology

namespace OnePatch.Boundary
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

section Division

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}

/-- A degree m homogeneous polynomial, represented on the diagonal. -/
def diag (P : V [×m]→L[ℝ] F) (v : V) : F := P (fun _ => v)

theorem diag_continuous (P : V [×m]→L[ℝ] F) : Continuous (diag P) :=
  P.cont.comp (continuous_pi fun _ => continuous_id)

theorem diag_smul (P : V [×m]→L[ℝ] F) (a : ℝ) (v : V) :
    diag P (a • v) = a ^ m • diag P v := by
  simpa [diag] using P.map_smul_univ (fun _ => a) (fun _ => v)

theorem diag_zero_degree (P : V [×0]→L[ℝ] F) (v w : V) :
    diag P v = diag P w := by
  unfold diag
  exact congrArg P (Subsingleton.elim _ _)

variable (l : V →L[ℝ] ℝ) (e : V)

/-- Projection onto the tangent hyperplane when l e = 1. -/
def tangent : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - l.smulRight e

theorem tangent_eq (v : V) : tangent l e v = v - l v • e := rfl

theorem tangent_kernel (he : l e = 1) (v : V) : l (tangent l e v) = 0 := by
  simp [tangent_eq, he]

private theorem diag_last (P : V [×(m+1)]→L[ℝ] F) (v : V) :
    diag P v = diag P.curryRight v v := by
  exact congrArg (fun Q => diag Q v) P.uncurry_curryRight.symm

/-- Evaluate the last argument at e and the other arguments tangentially. -/
private def contract (A : V [×m]→L[ℝ] (V →L[ℝ] F)) : V [×m]→L[ℝ] F :=
  (ContinuousLinearMap.apply ℝ F e).compContinuousMultilinearMap
    (A.compContinuousLinearMap (fun _ => tangent l e))

private theorem split_last (P : V [×(m+1)]→L[ℝ] F) (v : V) :
    diag P v - diag P (tangent l e v) =
      l v • diag (contract l e P.curryRight) v +
        (diag P.curryRight v - diag P.curryRight (tangent l e v)) v := by
  rw [diag_last, diag_last]
  let A := diag P.curryRight v
  let B := diag P.curryRight (tangent l e v)
  change A v - B (tangent l e v) = l v • B e + (A - B) v
  rw [tangent_eq, map_sub, map_smul, ContinuousLinearMap.sub_apply]
  abel

/-- Divide P(v) − P(v − l(v)e) by l(v). Currying the last slot and
inducting on the others constructs the quotient in every degree. -/
theorem divide (P : V [×(m+1)]→L[ℝ] F) :
    ∃ Q : V [×m]→L[ℝ] F, ∀ v : V,
      diag P v - diag P (tangent l e v) = l v • diag Q v := by
  induction m generalizing F with
  | zero =>
    refine ⟨contract l e P.curryRight, fun v => ?_⟩
    rw [split_last, diag_zero_degree P.curryRight v (tangent l e v), sub_self]
    simp
  | succ m ih =>
    obtain ⟨Q, hQ⟩ := ih P.curryRight
    let R : V [×(m+1)]→L[ℝ] F := Q.uncurryRight
    refine ⟨contract l e P.curryRight + R, fun v => ?_⟩
    rw [split_last, hQ, ContinuousLinearMap.smul_apply]
    change _ = l v • (diag (contract l e P.curryRight) v + diag Q v v)
    rw [smul_add]

end Division

section Sphere

/-- Unit velocities with the subspace topology. -/
abbrev Vel (V : Type) [NormedAddCommGroup V] := {v : V // ‖v‖ = 1}

def direction (v : V) (hv : v ≠ 0) : Vel V :=
  ⟨‖v‖⁻¹ • v, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)⟩

variable {m : ℕ} {l : V →L[ℝ] ℝ} {e : V}

theorem zero_on_kernel (P : V [×m]→L[ℝ] ℝ)
    (u : Vel V) (hu : l u = 0) (h : ∀ v : Vel V, l v = 0 → diag P v = 0)
    (v : V) (hv : l v = 0) : diag P v = 0 := by
  by_cases hv' : v = 0
  · have h' := diag_smul P 0 (u : V)
    rw [zero_smul, h u hu, smul_zero] at h'
    exact hv' ▸ h'
  have hl : l (direction v hv') = 0 := by
    change l (‖v‖⁻¹ • v) = 0
    rw [map_smul, hv, smul_zero]
  have hz := h _ hl
  change diag P (‖v‖⁻¹ • v) = 0 at hz
  rw [diag_smul, smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left
    (pow_ne_zero m (inv_ne_zero (norm_ne_zero_iff.mpr hv')))

/-- At a tangential direction v the normalized curve v + s e consists
of transverse directions for s ≠ 0. This gives the needed density without
any finite dimensionality or measure assumption. -/
theorem transverse_ext (he : l e = 1) {f g : Vel V → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ v : Vel V, l v ≠ 0 → f v = g v) : f = g := by
  funext v
  by_cases hv : l v = 0
  · let x : ℝ → V := fun s => v.val + s • e
    have hl (s : ℝ) : l (x s) = s := by simp [x, hv, he]
    have hn (s : ℝ) : x s ≠ 0 := by
      intro hs
      have h₀ : s = 0 := by rw [← hl s, hs, map_zero]
      have h₁ : v.val = 0 := by simpa [x, h₀] using hs
      have h₂ := v.property
      rw [h₁, norm_zero] at h₂
      exact zero_ne_one h₂
    let c : ℝ → Vel V := fun s => direction (x s) (hn s)
    have hx : Continuous x := continuous_const.add (continuous_id.smul continuous_const)
    have hc : Continuous c :=
      ((hx.norm.inv₀ (fun s => norm_ne_zero_iff.mpr (hn s))).smul hx).subtype_mk _
    have h₀ : c 0 = v := by
      apply Subtype.ext
      change ‖x 0‖⁻¹ • x 0 = v.val
      simp [x, v.property]
    have hlim : Tendsto c (𝓝[≠] (0 : ℝ)) (𝓝 v) :=
      h₀ ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique_of_eventuallyEq ((hf.tendsto v).comp hlim)
      ((hg.tendsto v).comp hlim) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    apply h
    change l (‖x s‖⁻¹ • x s) ≠ 0
    rw [map_smul, hl, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hn s))) hs
  exact h v hv

/-- Traces of the allowed primitive polynomials, with the degree −1
space defined to be zero. -/
def Primitive : ℕ → (Vel V → ℝ) → Prop
  | 0, w => w = 0
  | m+1, w => ∃ Q : V [×m]→L[ℝ] ℝ, w = fun v => diag Q v.val

/-- Fibrewise boundary division. The tangential unit vector u exists for
a boundary hypersurface in dimension at least two. -/
theorem primitive_of_equation (he : l e = 1) (u : Vel V) (hu : l u = 0)
    (P : V [×m]→L[ℝ] ℝ) {w : Vel V → ℝ} (hw : Continuous w)
    (h : ∀ v : Vel V, l v * w v = diag P v.val) : Primitive m w := by
  have hk : ∀ v : V, l v = 0 → diag P v = 0 := by
    apply zero_on_kernel P u hu
    intro v hv
    rw [← h, hv, zero_mul]
  cases m with
  | zero =>
    apply transverse_ext he hw (continuous_const (y := (0 : ℝ)))
    intro v hv
    apply mul_left_cancel₀ hv
    rw [h, diag_zero_degree P v.val u.val, hk u hu, mul_zero]
  | succ m =>
    obtain ⟨Q, hQ⟩ := divide l e P
    refine ⟨Q, transverse_ext he hw ((diag_continuous Q).comp continuous_subtype_val) ?_⟩
    intro v hv
    apply mul_left_cancel₀ hv
    have hv' := hQ v.val
    rw [hk _ (tangent_kernel l e he v.val), sub_zero, smul_eq_mul] at hv'
    exact (h v).trans hv'

end Sphere

section Jets

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- An angular projection independent of the normal coordinate kills all
normal jets as soon as it kills the original curve. Only right derivatives
are used at zero. -/
theorem projected_jets (P : H →L[ℝ] H) {R : ℝ} (w : ℕ → ℝ → H)
    (hw : ∀ j, ∀ r ∈ Ico 0 R, HasDerivWithinAt (w j) (w (j+1) r) (Ico 0 R) r)
    (h : ∀ r ∈ Ico 0 R, P (w 0 r) = 0) :
    ∀ j, ∀ r ∈ Ico 0 R, P (w j r) = 0 := by
  intro j
  induction j with
  | zero => exact h
  | succ j ih =>
    intro r hr
    have hd := P.hasFDerivAt.comp_hasDerivWithinAt r (hw j r hr)
    have hz : HasDerivWithinAt (P ∘ w j) 0 (Ico 0 R) r :=
      (hasDerivWithinAt_const r (Ico 0 R) (0 : H)).congr_of_mem ih hr
    have hu := uniqueDiffOn_Ico 0 R r hr
    exact (hd.derivWithin hu).symm.trans (hz.derivWithin hu)

omit [NormedSpace ℝ V] in
theorem compact_velocity [ProperSpace V] : CompactSpace (Vel V) := by
  apply isCompact_iff_compactSpace.mp
  simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : V) 1

variable [CompactSpace (Vel V)] {m : ℕ} {Y : Type*}

/-- The boundary argument for all ranks, including m = 0. The variable y
runs over the entire boundary chart. The transport hypothesis records the
differentiated equation once every lower normal jet vanishes identically as
a function of y and of velocity. The conclusion also kills every source
jet evaluated on the diagonal, on the full tangent space. -/
theorem normal_jets {R : ℝ} (hR : 0 < R)
    (l : Y → V →L[ℝ] ℝ) (e : Y → V) (u : Y → Vel V)
    (he : ∀ y, l y (e y) = 1) (hu : ∀ y, l y (u y) = 0)
    (P : C(Vel V, ℝ) →L[ℝ] C(Vel V, ℝ))
    (hfix : ∀ f : C(Vel V, ℝ), Primitive m f → P f = f)
    (w : ℕ → Y → ℝ → C(Vel V, ℝ)) (Q : ℕ → Y → V [×m]→L[ℝ] ℝ)
    (hw : ∀ j y, ∀ r ∈ Ico 0 R,
      HasDerivWithinAt (w j y) (w (j+1) y r) (Ico 0 R) r)
    (h₀ : ∀ y, w 0 y 0 = 0) (hP : ∀ y, ∀ r ∈ Ico 0 R, P (w 0 y r) = 0)
    (htransport : ∀ j, (∀ i ≤ j, ∀ y, w i y 0 = 0) → ∀ y (v : Vel V),
      l y v * w (j+1) y 0 v = diag (Q j y) v.val) :
    (∀ j y, w j y 0 = 0) ∧ (∀ j y v, diag (Q j y) v = 0) := by
  have hz : ∀ j y, w j y 0 = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => exact h₀
      | succ j =>
        intro y
        have hp := primitive_of_equation (he y) (u y) (hu y) (Q j y)
          (w (j+1) y 0).continuous
          (htransport j (fun i hi => ih i (Nat.lt_succ_of_le hi)) y)
        have hproj := projected_jets P (fun i => w i y) (fun i => hw i y)
          (hP y) (j+1) 0 ⟨le_rfl, hR⟩
        exact (hfix _ hp).symm.trans hproj
  refine ⟨hz, fun j y v => ?_⟩
  apply zero_on_kernel (l := 0) (Q j y) (u y) rfl _ v rfl
  intro z _
  rw [← htransport j (fun i _ => hz i) y z, hz, ContinuousMap.zero_apply, mul_zero]

end Jets

section Tangential

variable {Y H : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Once a normal jet vanishes identically on a boundary chart, all its
tangential derivatives vanish. One can take H to be the space of angular
profiles or the scalars after evaluating at a velocity. -/
theorem tangential_jets {s : Set Y} (J : ℕ → Y → H)
    (hz : ∀ j, ∀ y ∈ s, J j y = 0) (j k : ℕ) {y : Y} (hy : y ∈ s) :
    iteratedFDerivWithin ℝ k (J j) s y = 0 := by
  have h : EqOn (J j) (fun _ => 0) s := hz j
  rw [iteratedFDerivWithin_congr h hy k, iteratedFDerivWithin_zero_fun]
  rfl

end Tangential

section Extension

open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s U : Set E}

/-- Glue a function and the zero function across an interface where the
value and first derivative vanish. The condition hrel says that s is
relatively closed in the open chart U. -/
theorem zero_extension_derivative
    (hrel : ∀ x ∈ U, x ∉ s → sᶜ ∈ 𝓝 x)
    {f : E → F} (hf : DifferentiableOn ℝ f s)
    (hz : ∀ x ∈ U, x ∈ s → s ∉ 𝓝 x → f x = 0 ∧ fderivWithin ℝ f s x = 0)
    {x : E} (hx : x ∈ U) :
    HasFDerivAt (s.indicator f) (s.indicator (fderivWithin ℝ f s) x) x := by
  by_cases h : x ∈ s
  · rw [indicator_of_mem h]
    have hd : HasFDerivWithinAt (s.indicator f) (fderivWithin ℝ f s x) s x :=
      (hf x h).hasFDerivWithinAt.congr' (fun _ hy => indicator_of_mem hy _) h
    by_cases hne : s ∈ 𝓝 x
    · exact hd.hasFDerivAt hne
    obtain ⟨h₀, h₁⟩ := hz x hx h hne
    rw [h₁] at hd ⊢
    have hzero : HasFDerivWithinAt (s.indicator f) (0 : E →L[ℝ] F) sᶜ x :=
      (hasFDerivWithinAt_const (0 : F) x sᶜ).congr
        (fun _ hy => indicator_of_not_mem hy _) (by rw [indicator_of_mem h, h₀])
    exact (hd.union hzero).hasFDerivAt (by simp)
  rw [indicator_of_not_mem h]
  exact ((hasFDerivWithinAt_const (0 : F) x sᶜ).congr'
    (fun _ hy => indicator_of_not_mem hy _) h).hasFDerivAt (hrel x hx h)

/-- Joint smoothness of extension by zero in a chart, given flatness of
the full one-sided jets on its interface. -/
theorem smooth_zero_extension (hU : IsOpen U) (hs : UniqueDiffOn ℝ s)
    (hrel : ∀ x ∈ U, x ∉ s → sᶜ ∈ 𝓝 x)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f s)
    (hflat : ∀ x ∈ U, x ∈ s → s ∉ 𝓝 x → ∀ j,
      iteratedFDerivWithin ℝ j f s x = 0) :
    ContDiffOn ℝ ∞ (s.indicator f) U := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    intro x hx
    have hd := (contDiffOn_infty_iff_fderivWithin hs).mp hf
    suffices HasFDerivAt (s.indicator f) (s.indicator (fderivWithin ℝ f s) x) x from
      this.continuousAt.continuousWithinAt
    refine zero_extension_derivative hrel hd.1 (fun y hy h hne => ?_) hx
    constructor
    · apply norm_eq_zero.mp
      rw [← norm_iteratedFDerivWithin_zero (𝕜 := ℝ) (s := s), hflat y hy h hne, norm_zero]
    · apply norm_eq_zero.mp
      rw [← norm_iteratedFDerivWithin_one f (hs y h), hflat y hy h hne, norm_zero]
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    obtain ⟨hd, hd'⟩ := (contDiffOn_infty_iff_fderivWithin hs).mp hf
    have hv : ∀ x ∈ U, x ∈ s → s ∉ 𝓝 x → f x = 0 ∧ fderivWithin ℝ f s x = 0 := by
      intro x hx h hne
      constructor
      · apply norm_eq_zero.mp
        rw [← norm_iteratedFDerivWithin_zero (𝕜 := ℝ) (s := s), hflat x hx h hne, norm_zero]
      · apply norm_eq_zero.mp
        rw [← norm_iteratedFDerivWithin_one f (hs x h), hflat x hx h hne, norm_zero]
    have H := fun x hx => zero_extension_derivative hrel hd hv (x := x) hx
    refine ⟨fun x hx => (H x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine (ih hd' ?_).congr (fun x hx => (H x hx).fderiv)
    intro x hx h hne j
    apply norm_eq_zero.mp
    rw [norm_iteratedFDerivWithin_fderivWithin hs h, hflat x hx h hne, norm_zero]

end Extension

end
end OnePatch.Boundary
