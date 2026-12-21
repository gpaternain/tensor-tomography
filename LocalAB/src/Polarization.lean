import Ray
import Mathlib.GroupTheory.Perm.Fin

/-!
A real symmetric tensor is determined by its diagonal on a nonempty
open patch of the unit sphere. Differentiating the homogeneous polynomial
recovers the diagonal of each single contraction. This proves injectivity
in every rank, including zero, by induction.
-/

namespace OnePatch.Polarization
open Boundary Filter Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

def Symmetric (A : E [×m]→L[ℝ] ℝ) : Prop :=
  ∀ (u : Fin m → E) (σ : Equiv.Perm (Fin m)), A (u ∘ σ) = A u

theorem Symmetric.contract {A : E [×(m+1)]→L[ℝ] ℝ} (h : Symmetric A) (y : E) :
    Symmetric (A.curryLeft y) := by
  intro u σ
  rw [ContinuousMultilinearMap.curryLeft_apply, ContinuousMultilinearMap.curryLeft_apply]
  rw [← h (Fin.cons y u) (Equiv.Perm.decomposeFin.symm (0,σ))]
  apply congrArg A
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

theorem Symmetric.derivative {A : E [×(m+1)]→L[ℝ] ℝ} (h : Symmetric A) (x y : E) :
    fderiv ℝ (diag A) x y = ((m : ℝ) + 1) * diag (A.curryLeft y) x := by
  let d : E →L[ℝ] (Fin (m+1) → E) := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ E)
  have hd := (A.hasFDerivAt (d x)).comp x (d.hasFDerivAt)
  change fderiv ℝ (A ∘ d) x y = _
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply]
  have he (i : Fin (m+1)) : A (Function.update (d x) i (d y i)) = diag (A.curryLeft y) x := by
    rw [diag, ContinuousMultilinearMap.curryLeft_apply, ← h _ (Equiv.swap 0 i)]
    apply congrArg A
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [Function.comp_apply, Equiv.swap_apply_left, Function.update_self]
      simp [d]
    · have hn : Equiv.swap 0 i k.succ ≠ i := by
        intro he
        exact Fin.succ_ne_zero k ((Equiv.swap 0 i).injective
          (he.trans (Equiv.swap_apply_left 0 i).symm))
      rw [Function.comp_apply, Function.update_of_ne hn]
      simp [d]
  simp [he]

theorem determine {A B : E [×m]→L[ℝ] ℝ} (ha : Symmetric A) (hb : Symmetric B)
    (h : diag A = diag B) : A = B := by
  induction m with
  | zero =>
    apply ContinuousMultilinearMap.ext
    intro y
    have hy : y = (fun _ => (0:E)) := funext (fun i => Fin.elim0 i)
    rw [hy]
    exact congrFun h 0
  | succ m ih =>
    have he : A.curryLeft = B.curryLeft := by
      apply ContinuousLinearMap.ext
      intro y
      apply ih (ha.contract y) (hb.contract y)
      funext x
      apply mul_left_cancel₀ (show (m:ℝ) + 1 ≠ 0 by positivity)
      rw [← ha.derivative, ← hb.derivative, h]
    rw [← A.uncurry_curryLeft, ← B.uncurry_curryLeft, he]

theorem patch {A B : E [×m]→L[ℝ] ℝ} (ha : Symmetric A) (hb : Symmetric B)
    (v : Vel E) (h : ∀ᶠ z in 𝓝 v, diag A z.val = diag B z.val) : A = B :=
  determine ha hb (Fibre.determine A B v h)

theorem sphere [Nontrivial E] {A B : E [×m]→L[ℝ] ℝ} (ha : Symmetric A) (hb : Symmetric B)
    (h : ∀ z : Vel E, diag A z.val = diag B z.val) : A = B := by
  obtain ⟨y,hy⟩ := exists_ne (0:E)
  exact patch ha hb (direction y hy) (Eventually.of_forall h)

end
end OnePatch.Polarization
