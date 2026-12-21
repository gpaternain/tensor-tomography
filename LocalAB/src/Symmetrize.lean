import Polarization
import Reduction

/-!
Finite permutation averaging preserves the polynomial on the diagonal,
and produces its unique symmetric representative in every degree.
In a finite-dimensional frame this is a continuous linear operation
on the coefficient space, so smooth dependence is preserved.
-/
namespace OnePatch.Symmetrize
open Boundary Projection Ray Reduction Polarization
open scoped ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}

def permute (σ : Equiv.Perm (Fin j)) : (E [×j]→L[ℝ] ℝ) →ₗ[ℝ] (E [×j]→L[ℝ] ℝ) where
  toFun A := A.domDomCongr σ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def average : (E [×j]→L[ℝ] ℝ) →ₗ[ℝ] (E [×j]→L[ℝ] ℝ) :=
  (Fintype.card (Equiv.Perm (Fin j)) : ℝ)⁻¹ •
    ∑ σ : Equiv.Perm (Fin j), permute σ

theorem average_apply (A : E [×j]→L[ℝ] ℝ) (u : Fin j → E) :
    average A u = (Fintype.card (Equiv.Perm (Fin j)) : ℝ)⁻¹ *
       ∑ σ : Equiv.Perm (Fin j), A (u ∘ σ) := by
  rw [average, LinearMap.smul_apply, LinearMap.sum_apply,
      ContinuousMultilinearMap.smul_apply, ContinuousMultilinearMap.sum_apply]
  rfl

theorem symmetric (A : E [×j]→L[ℝ] ℝ) : Symmetric (average A) := by
  intro u σ
  rw [average_apply,average_apply]
  apply congrArg (fun x : ℝ => (Fintype.card (Equiv.Perm (Fin j)) : ℝ)⁻¹ * x)
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Equiv.Perm (Fin j) => A (u ∘ τ))

theorem diagonal (A : E [×j]→L[ℝ] ℝ) : diag (average A) = diag A := by
  funext v
  rw [diag,average_apply]
  change _ * (∑ _ : Equiv.Perm (Fin j), diag A v) = diag A v
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]

theorem unique (A B : E [×j]→L[ℝ] ℝ) (hb : Symmetric B) (h : diag A = diag B) :
    average A = B := determine (symmetric A) hb ((diagonal A).trans h)

variable {Q : Type} {γ : Family E Q} [FiniteDimensional ℝ E]

theorem smooth {a : E → E [×j]→L[ℝ] ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun x => average (a x)) := by
  letI := Projection.finite (E := E) j ℝ
  exact (average (E := E) (j := j)).toContinuousLinearMap.contDiff.comp ha

theorem represent {F : E × Vel E → ℝ} (h : Potential γ j F) :
    ∃ a : E → E [×j]→L[ℝ] ℝ, (∀ x, Symmetric (a x)) ∧ ContDiff ℝ ∞ a ∧
      (∀ x ∈ γ.bd, a x = 0) ∧ Derivative γ a F := by
  obtain ⟨a,ha,hb,hd⟩ := h
  refine ⟨fun x => average (a x),fun _ => symmetric _,smooth ha,?_,?_⟩
  · intro x hx
    exact (congrArg average (hb x hx)).trans (map_zero average)
  · have he : eval (fun x => average (a x)) = eval a := by
      funext p
      exact congrFun (diagonal (a p.1)) p.2.val
    unfold Derivative
    rw [he]
    exact hd

variable {G H V W : Type} [TopologicalSpace G] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [T2Space G] [PreconnectedSpace G]
  [NoncompactSpace G] [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ W] {u : E × Vel E → ℝ}

/-- The conditional reduction with a smooth symmetric potential. -/
theorem potential (hn : 1 < Module.rank ℝ E)
    (f : E → E [×(j+1)]→L[ℝ] ℝ)
    (hc : ∀ q, Continuous (fun t => eval f (γ.path q t)))
    (hp : Ray.Primitive γ (eval f) u) (hu : Continuous u)
    (hs : ∀ v, ContDiff ℝ ∞ (fun x => u (x,v)))
    (ext : ∀ s : Sampler E j, (∀ x ∈ γ.bd, ∀ v, u (x,v) = 0) →
      Nonempty (Extension G H V W s u))
    (hz : ray γ (eval f) = 0) :
    ∃ a : E → E [×j]→L[ℝ] ℝ, (∀ x, Symmetric (a x)) ∧ ContDiff ℝ ∞ a ∧
      (∀ x ∈ γ.bd, a x = 0) ∧ Derivative γ a (eval f) :=
  represent (Reduction.potential hn f hc hp hu hs ext hz)

end
end OnePatch.Symmetrize
