import IABoundary
import IRFlat

/-! The Euclidean metric satisfies the public geometric hypotheses even
when the orthonormal frame selected by choice varies with the base point. -/

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric OnePatch.RankTwo RayBall Glancing
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5400

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def euclideanMetric (_ : E) : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ

theorem euclidean_smooth : SmoothMetric (euclideanMetric (E := E)) univ := by
  refine ⟨contDiffOn_const,fun _ _ v w => real_inner_comm w v,?_⟩
  intro x _ v hv
  change 0 < ⟪v,v⟫
  rw [real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hv)

namespace EuclideanFrame

variable {σ : E → E →L[ℝ] E}
  (hs : ContDiff ℝ ∞ σ) (hi : ∀ x, (σ x).IsInvertible)
  (ho : ∀ x v w, ⟪σ x v,σ x w⟫ = ⟪v,w⟫)

include ho in
private theorem norm_eq (x v : E) : ‖σ x v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner,ho,← norm_eq_sqrt_real_inner]

include hi in
private theorem cancel (x v : E) : σ x ((σ x).inverse v) = v :=
  ((hi x).inverse_apply_eq.mp rfl).symm

include hs ho in
private theorem skew (x v w d : E) :
    ⟪σ x v,(fderiv ℝ σ x d) w⟫ + ⟪σ x w,(fderiv ℝ σ x d) v⟫ = 0 := by
  have h := (hs.differentiable (by simp) x).hasFDerivAt
  have hd := (h.clm_apply (hasFDerivAt_const v x)).inner ℝ
    (h.clm_apply (hasFDerivAt_const w x))
  have he := hd.unique ((hasFDerivAt_const ⟪v,w⟫ x).congr_of_eventuallyEq
    (Eventually.of_forall (fun y => ho y v w)))
  have e := DFunLike.congr_fun he d
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.zero_apply,map_zero,zero_add,fderivInnerCLM_apply] at e
  rw [real_inner_comm (σ x w)] at e
  exact e

variable [FiniteDimensional ℝ E]

include hs hi ho in
private theorem acceleration (x v : E) :
    σ x ((leviFrame σ).Γ x v v) = fderiv ℝ σ x (σ x v) v := by
  have h : (leviFrame σ).Γ x v v = (σ x).inverse (fderiv ℝ σ x (σ x v) v) := by
    apply ext_inner_left ℝ
    intro u
    rw [leviFrame_inner,frameKoszul]
    have eq (a b c : E) : ⟪a,frameBracket σ x b c⟫ =
        ⟪σ x a,fderiv ℝ σ x (σ x b) c⟫ - ⟪σ x a,fderiv ℝ σ x (σ x c) b⟫ := by
      rw [← ho x a (frameBracket σ x b c), frameBracket, cancel hi, inner_sub_right]
    rw [eq,eq,eq,← ho x u ((σ x).inverse _),cancel hi]
    linarith [skew hs ho x v u (σ x v), skew hs ho x v v (σ x u)]
  rw [h,cancel hi]

def path (σ : E → E →L[ℝ] E) (p : ℝ × E × E) : E :=
  p.2.1 + p.1 • σ p.2.1 p.2.2

def motion (σ : E → E →L[ℝ] E) (p : ℝ × E × E) : E × E :=
  (path σ p, (σ (path σ p)).inverse (σ p.2.1 p.2.2))

include hs hi in
private theorem smooth : ContDiff ℝ ∞ (motion σ) := by
  have hd : ContDiff ℝ ∞ (fun x => (σ x).inverse) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      (hi x).contDiffAt_map_inverse.comp x hs.contDiffAt
  have hv : ContDiff ℝ ∞ (fun p : ℝ × E × E => σ p.2.1 p.2.2) :=
    (hs.comp contDiff_snd.fst).clm_apply contDiff_snd.snd
  have hx : ContDiff ℝ ∞ (path σ) := contDiff_snd.fst.add (contDiff_fst.smul hv)
  exact hx.prodMk ((hd.comp hx).clm_apply hv)

include hs hi ho in
private theorem ode (z : E × E) (t : ℝ) :
    HasDerivAt (fun r => motion σ (r,z))
      (geodesicField (leviFrame σ) (motion σ (t,z))) t := by
  let x := fun r => path σ (r,z)
  let y := fun r => (motion σ (r,z)).2
  have hx : HasDerivAt x (σ z.1 z.2) t := by
    have h := ((hasDerivAt_id' t).smul_const (σ z.1 z.2)).const_add z.1
    rw [one_smul] at h
    exact h
  have hy : HasDerivAt y (deriv y t) t :=
    (((smooth hs hi).snd.comp (contDiff_id.prodMk (contDiff_const (c := z)))).differentiable
      (by simp) t).hasDerivAt
  have he (r : ℝ) : σ (x r) (y r) = σ z.1 z.2 := cancel hi _ _
  have d := (((hs.differentiable (by simp) (x t)).hasFDerivAt.comp_hasDerivAt t hx).clm_apply hy)
  have e := d.unique ((hasDerivAt_const t (σ z.1 z.2)).congr_of_eventuallyEq
    (Eventually.of_forall he))
  have ey : deriv y t = -(leviFrame σ).Γ (x t) (y t) (y t) := by
    have hinj : Function.Injective (σ (x t)) := by
      obtain ⟨A,hA⟩ := hi (x t)
      rw [← hA]
      exact A.injective
    apply hinj
    rw [map_neg, acceleration hs hi ho,he]
    exact eq_neg_of_add_eq_zero_right e
  rw [ey] at hy
  rw [← he t] at hx
  exact hx.prodMk hy

include hs hi ho in
theorem global : GlobalFlow (leviFrame σ) (motion σ) := by
  refine ⟨smooth hs hi,?_,?_,?_,?_⟩
  · intro z
    have h : path σ (0,z) = z.1 := by simp [path]
    unfold motion
    rw [h,show (σ z.1).inverse (σ z.1 z.2) = z.2 from (hi _).inverse_apply_eq.mpr rfl]
  · intro t z
    change ‖(σ (path σ (t,z))).inverse (σ z.1 z.2)‖ = _
    rw [← norm_eq ho (path σ (t,z)) ((σ _).inverse _), cancel hi,norm_eq ho]
  · intro t s z
    have e : σ (motion σ (t,z)).1 (motion σ (t,z)).2 = σ z.1 z.2 := cancel hi _ _
    have k : path σ (s,motion σ (t,z)) = path σ (t+s,z) := by
      change (motion σ (t,z)).1 + s • σ (motion σ (t,z)).1 (motion σ (t,z)).2 = _
      rw [e]
      simp [motion,path,add_smul,add_assoc]
    change (path σ (s,motion σ (t,z)),
      (σ (path σ (s,motion σ (t,z)))).inverse
        (σ (motion σ (t,z)).1 (motion σ (t,z)).2)) = _
    rw [k,e]
    rfl
  · exact Eventually.of_forall fun _ _ z _ _ => Eventually.of_forall fun t => ode hs hi ho z t

include hs hi ho in
theorem second (z : E × E) :
    fderiv ℝ (along (leviFrame σ) ballFunction) z
      (geodesicField (leviFrame σ) z) = 2 * ‖z.2‖ ^ 2 := by
  have he : along (leviFrame σ) ballFunction =
      fun p => ⟪p.1,σ p.1 p.2⟫ + ⟪p.1,σ p.1 p.2⟫ := by
    funext p
    have hd := (hasStrictFDerivAt_norm_sq p.1).hasFDerivAt.sub_const (1:ℝ)
    change fderiv ℝ ballFunction p.1 (σ p.1 p.2) = _
    rw [show fderiv ℝ ballFunction p.1 = _ from hd.fderiv]
    simp [two_smul]
  have h := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have hd := h.inner ℝ (((hs.differentiable (by simp) z.1).hasFDerivAt.comp z h).clm_apply
    hasFDerivAt_snd)
  have hf : fderiv ℝ (fun p : E × E => ⟪p.1,σ p.1 p.2⟫ + ⟪p.1,σ p.1 p.2⟫) z =
      _ := (hd.add hd).fderiv
  rw [he,hf]
  simp [geodesicField,show (leviFrame σ).σ = σ from rfl,acceleration hs hi ho,
    real_inner_self_eq_norm_sq,norm_eq ho,two_mul]

omit [FiniteDimensional ℝ E] in
include ho in
theorem escape : Escapes (motion σ) := by
  intro z hz hv
  exact straight_escape (z.1,σ z.1 z.2) hz ((norm_eq ho _ _).trans hv)

omit [FiniteDimensional ℝ E] in
include hi in
theorem regular : ClosedNoConjugate (motion σ) := by
  intro z _ _ t _ _
  have h : expFlow (motion σ) z.1 = fun w => z.1 + σ z.1 w := by
    funext w
    change z.1 + ‖w‖ • σ z.1 (‖w‖⁻¹ • w) = _
    rw [← map_smul]
    by_cases hw : w = 0
    · simp [hw]
    · rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hw)]
  rw [h,(((σ z.1).hasFDerivAt (x := t • z.2)).const_add z.1).fderiv]
  exact hi z.1

end EuclideanFrame

variable [FiniteDimensional ℝ E]

/-- A witness for the public metric predicate in every finite dimension.
The proof does not assume the frame selected by choice is constant. -/
theorem euclidean_simple : SimpleMetric (euclideanMetric (E := E)) univ := by
  let σ := metricFrame (euclideanMetric (E := E)) univ
  have hA := euclidean_smooth (E := E)
  obtain ⟨hs',hi',ho'⟩ := metricFrame_spec hA
  have hs : ContDiff ℝ ∞ σ := contDiffOn_univ.mp hs'
  have hi : ∀ x, (σ x).IsInvertible := fun x => hi' x (mem_univ _)
  have ho : ∀ x v w, ⟪σ x v,σ x w⟫ = ⟪v,w⟫ := fun x => ho' x (mem_univ _)
  have H := independence (EuclideanFrame.global hs hi ho)
    (metricFlow_spec isOpen_univ (subset_univ _) hA) hs (leviFrame_smooth hs hi)
  refine ⟨hA,?_,H.1.mp (EuclideanFrame.escape ho),H.2.1.mp (EuclideanFrame.regular hi)⟩
  intro z _ hv _
  rw [EuclideanFrame.second hs hi ho,hv]
  norm_num

end
end OnePatch.Physical.Geometry.Contour
