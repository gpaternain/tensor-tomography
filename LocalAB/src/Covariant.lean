import RankTwo
import Symmetrize

/-! The connection in a smooth frame and diagonal transport in every rank.
Each covariant slot contributes its own connection term. -/
namespace OnePatch.Covariant
open Boundary Projection Ray Reduction Polarization Set
open RankTwo (Geodesic Covers Frame)
open scoped ContDiff
noncomputable section
variable {E Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}

abbrev T (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) :=
  E [×j]→L[ℝ] ℝ

def insert (A : T E j) (i : Fin j) (L : E →L[ℝ] E) : T E j :=
  A.compContinuousLinearMap (Function.update (fun _ => ContinuousLinearMap.id ℝ E) i L)

theorem insert_apply (A : T E j) (i : Fin j) (L : E →L[ℝ] E) (y : Fin j → E) :
    insert A i L y = A (Function.update y i (L (y i))) := by
  rw [insert,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  apply congrArg A
  funext k
  by_cases hk : k = i
  · subst k; simp
  · simp [Function.update_of_ne hk]

def slot (A : T E j) (i : Fin j) (Γ : E →L[ℝ] E →L[ℝ] E) : E →ₗ[ℝ] T E j where
  toFun v := insert A i (Γ v)
  map_add' v w := by
    apply ContinuousMultilinearMap.ext
    intro y
    simp only [map_add, ContinuousMultilinearMap.add_apply, insert_apply,
      ContinuousLinearMap.add_apply, ContinuousMultilinearMap.map_update_add]
  map_smul' r v := by
    apply ContinuousMultilinearMap.ext
    intro y
    simp only [map_smul, ContinuousMultilinearMap.smul_apply, insert_apply,
      ContinuousLinearMap.smul_apply, ContinuousMultilinearMap.map_update_smul,
      RingHom.id_apply]

variable [FiniteDimensional ℝ E] (g : Frame E) (a : E → T E j) (x : E)

/-- ∇a, with the differentiating vector in the first slot. -/
def nabla : T E (j+1) :=
  ContinuousLinearMap.uncurryLeft
    ((fderiv ℝ a x).comp (g.σ x) - ∑ i, (slot (a x) i (g.Γ x)).toContinuousLinearMap)

theorem formula (y : Fin (j+1) → E) :
    nabla g a x y =
      (fderiv ℝ a x (g.σ x (y 0))) (Fin.tail y) -
        ∑ i, a x (Function.update (Fin.tail y) i (g.Γ x (y 0) (Fin.tail y i))) := by
  simp only [nabla,ContinuousLinearMap.uncurryLeft_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply,ContinuousMultilinearMap.sub_apply,
    ContinuousLinearMap.sum_apply, ContinuousMultilinearMap.sum_apply]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => insert_apply (a x) i _ _)

variable {g a x} {γ : Family E Q} {O : Set E}

theorem chain (hg : Geodesic γ g) (ha : ContDiff ℝ ∞ a)
    (q : Q) (t : ℝ) (ht : t ∈ Ioo 0 (γ.len q)) :
    HasDerivAt (fun r => eval a (γ.path q r)) (eval (nabla g a) (γ.path q t)) t := by
  obtain ⟨hx,hv⟩ := hg q t ht
  have hd := ((ha.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t hx
  have h := (hd.hasFDerivAt.linear_multilinear_comp (fun _ : Fin j => hv.hasFDerivAt)
    (ContinuousLinearMap.id ℝ (T E j))).hasDerivAt
  change HasDerivAt (fun r => eval a (γ.path q r)) _ t at h
  unfold eval diag
  rw [formula]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,one_smul,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.one_apply, map_neg,Finset.sum_neg_distrib, ← sub_eq_add_neg] at h
  exact h

/-- Symmetrization is by averaging over all permutations. -/
def ds (g : Frame E) (a : E → T E j) (x : E) : T E (j+1) :=
  Symmetrize.average (nabla g a x)

theorem identify [Nontrivial E] {f : E → T E (j+1)}
    (hg : Geodesic γ g) (cover : Covers γ O) (ha : ContDiff ℝ ∞ a)
    (hs : ∀ x ∈ O, Symmetric (f x)) (hd : Derivative γ a (eval f)) :
    EqOn f (ds g a) O := by
  intro x hx
  apply sphere (hs x hx) (Symmetrize.symmetric _)
  intro v
  obtain ⟨q,t,ht,he⟩ := cover x hx v
  have h := (hd q t ht).unique (chain hg ha q t ht)
  rw [he] at h
  rw [Symmetrize.diagonal]
  exact h

variable {G H V W : Type} [TopologicalSpace G] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [T2Space G] [PreconnectedSpace G]
  [NoncompactSpace G] [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ W] {u : E × Vel E → ℝ}

theorem potential [Nontrivial E] (hn : 1 < Module.rank ℝ E)
    (f : E → T E (j+1))
    (hg : Geodesic γ g) (cover : Covers γ O) (hs : ∀ x ∈ O, Symmetric (f x))
    (hc : ∀ q, Continuous (fun t => eval f (γ.path q t)))
    (hp : Ray.Primitive γ (eval f) u) (hu : Continuous u)
    (hsm : ∀ v, ContDiff ℝ ∞ (fun x => u (x,v)))
    (ext : ∀ s : Sampler E j, (∀ x ∈ γ.bd, ∀ v, u (x,v) = 0) →
      Nonempty (Extension G H V W s u))
    (hz : ray γ (eval f) = 0) :
    ∃ a : E → T E j, (∀ x, Symmetric (a x)) ∧ ContDiff ℝ ∞ a ∧
      (∀ x ∈ γ.bd, a x = 0) ∧ EqOn f (ds g a) O := by
  obtain ⟨a,hs',ha,hb,hd⟩ := Symmetrize.potential hn f hc hp hu hsm ext hz
  exact ⟨a,hs',ha,hb,identify hg cover ha hs hd⟩

end
end OnePatch.Covariant
