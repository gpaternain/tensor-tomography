import Reduction
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
Rank two in a smooth orthonormal frame. The matrix σ x takes frame
components to coordinate velocities. Γ x v w gives the frame connection
coefficients. We evaluate the ordinary symmetrized covariant derivative
and use weak solenoidality in the frame inner product.
-/
namespace OnePatch.RankTwo
open Boundary Projection Set MeasureTheory Filter Topology Ray Reduction
open scoped ContDiff
noncomputable section

variable {E Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ
abbrev Tensor (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E [×2]→L[ℝ] ℝ

structure Frame (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  σ : E → E →L[ℝ] E
  Γ : E → E →L[ℝ] E →L[ℝ] E

def cov (g : Frame E) (a : E → Form E) (x v w : E) :=
  (fderiv ℝ a x (g.σ x v)) w - a x (g.Γ x v w)

def sym (g : Frame E) (a : E → Form E) (x v w : E) :=
  (cov g a x v w + cov g a x w v) / 2

def pair (f : Tensor E) (v w : E) : ℝ :=
  (continuousMultilinearCurryFin1 ℝ E ℝ (f.curryLeft v)) w

def Symmetric (f : E → Tensor E) : Prop := ∀ x v w, pair (f x) v w = pair (f x) w v

def Geodesic (γ : Family E Q) (g : Frame E) : Prop :=
  ∀ q t, t ∈ Ioo 0 (γ.len q) →
    HasDerivAt (fun r => (γ.path q r).1)
      (g.σ (γ.path q t).1 (γ.path q t).2.val) t ∧
    HasDerivAt (fun r => (γ.path q r).2.val)
      (-(g.Γ (γ.path q t).1 (γ.path q t).2.val (γ.path q t).2.val)) t

def Covers (γ : Family E Q) (O : Set E) : Prop :=
  ∀ x ∈ O, ∀ v : Vel E, ∃ q t, t ∈ Ioo 0 (γ.len q) ∧ γ.path q t = (x,v)

theorem one (d : E [×1]→L[ℝ] ℝ) (v : E) :
    continuousMultilinearCurryFin1 ℝ E ℝ d v = diag d v := by
  rw [continuousMultilinearCurryFin1_apply]
  apply congrArg d
  funext i
  have hi : i = 0 := by omega
  rw [hi]
  rfl

theorem two (d : Tensor E) (v : E) : pair d v v = diag d v := by
  rw [pair,one,diag,ContinuousMultilinearMap.curryLeft_apply]
  apply congrArg d
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · rfl
  · rw [Subsingleton.elim k (0 : Fin 1)]
    rfl

theorem chain {γ : Family E Q} {g : Frame E} (hg : Geodesic γ g)
    {a : E → Form E} (ha : ContDiff ℝ ∞ a)
    (q : Q) (t : ℝ) (ht : t ∈ Ioo 0 (γ.len q)) :
    HasDerivAt (fun r => a (γ.path q r).1 (γ.path q r).2.val)
      (cov g a (γ.path q t).1 (γ.path q t).2.val (γ.path q t).2.val) t := by
  obtain ⟨hx,hv⟩ := hg q t ht
  have h := (((ha.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t hx).clm_apply hv
  simp only [map_neg,← sub_eq_add_neg] at h
  exact h

variable {f : E → Tensor E} {γ : Family E Q} {g : Frame E} {O : Set E}

/-- The derivative along all unit geodesics recovers the full diagonal. -/
theorem diagonal (hg : Geodesic γ g) (cover : Covers γ O)
    (h : Potential γ 1 (eval f)) :
    ∃ a : E → Form E, ContDiff ℝ ∞ a ∧ (∀ x ∈ γ.bd, a x = 0) ∧
      ∀ x ∈ O, ∀ v, pair (f x) v v = cov g a x v v := by
  obtain ⟨b,hb,hz,hd⟩ := h
  let a := (continuousMultilinearCurryFin1 ℝ E ℝ) ∘ b
  have ha : ContDiff ℝ ∞ a :=
    (continuousMultilinearCurryFin1 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hb
  refine ⟨a,ha,fun x hx => by simp [a,hz x hx],?_⟩
  intro x hx v
  have hu (z : Vel E) : diag (f x) z.val = cov g a x z.val z.val := by
    obtain ⟨q,t,ht,he⟩ := cover x hx z
    have heq : (fun r => eval b (γ.path q r)) =
        (fun r => a (γ.path q r).1 (γ.path q r).2.val) := funext fun _ => (one _ _).symm
    have hh := hd q t ht
    rw [heq] at hh
    have r := hh.unique (chain hg ha q t ht)
    rw [he] at r
    exact r
  rw [two]
  by_cases he : v = 0
  · subst v
    rw [← two]
    simp [pair,cov]
  have hk := hu (direction v he)
  change diag (f x) (‖v‖⁻¹ • v) = cov g a x (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) at hk
  rw [diag_smul, smul_eq_mul] at hk
  apply mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero (norm_ne_zero_iff.mpr he)))
  rw [hk]
  simp only [cov,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem polarize (hs : Symmetric f) {a : E → Form E}
    (hd : ∀ x ∈ O, ∀ v, pair (f x) v v = cov g a x v v) :
    ∀ x ∈ O, ∀ v w, pair (f x) v w = sym g a x v w := by
  intro x hx v w
  have h := hd x hx (v+w)
  have e₁ := hd x hx v
  have e₂ := hd x hx w
  have hsym := hs x v w
  simp only [sym, pair, cov, map_add, ContinuousLinearMap.add_apply] at *
  linarith only [h,e₁,e₂,hsym]

end
end OnePatch.RankTwo

