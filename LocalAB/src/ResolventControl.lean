import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness
import Mathlib.Analysis.NormedSpace.OperatorNorm.NormedSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 3. The two norms of a vertical elliptic denominator may be
different. The intended spaces are weighted Fourier Hilbert spaces, with
the domain carrying two more powers of λ than the range. No differential
operator is assumed bounded on unweighted L². -/
namespace OnePatch.Angular.Resolvent
open ContinuousLinearMap
noncomputable section
set_option maxHeartbeats 1500000

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

def Inverts (L : E →L[ℂ] F) (R : F →L[ℂ] E) : Prop :=
  (∀ y, L (R y) = y) ∧ (∀ x, R (L x) = x)

variable {L D : E →L[ℂ] F} {R S : F →L[ℂ] E}

theorem difference (hr : Inverts L R) (hs : Inverts (L + D) S) :
    S - R = -(R.comp (D.comp S)) := by
  ext y
  have h := hs.1 y
  rw [add_apply] at h
  have e := congrArg R h
  rw [map_add, hr.2] at e
  simp only [sub_apply, neg_apply, comp_apply]
  rw [← e, sub_add_eq_sub_sub, sub_self, zero_sub]

theorem sandwich (hr : Inverts L R) (hs : Inverts (L + D) S) (P : E →L[ℂ] G) :
    P.comp S = (P.comp R).comp (1 - D.comp S) := by
  ext y
  have h := hs.1 y
  rw [add_apply] at h
  simp only [comp_apply,sub_apply,one_apply]
  rw [← eq_sub_of_add_eq h,hr.2]

/-- The bound is in the lower weight of the range. P may include the
factor Nκ and the embedding into the M-weighted target space. -/
theorem weighted (hr : Inverts L R) (hs : Inverts (L + D) S) (P : E →L[ℂ] G) :
    ‖P.comp S - P.comp R‖ ≤ ‖P.comp R‖ * (‖D‖ * ‖S‖) ∧
    ‖P.comp S‖ ≤ ‖P.comp R‖ * (1 + ‖D‖ * ‖S‖) := by
  have e : P.comp S - P.comp R = -((P.comp R).comp (D.comp S)) := by
    rw [sandwich hr hs P]
    ext y
    simp only [comp_apply,sub_apply,neg_apply,one_apply,map_sub]
    abel
  have h : ‖P.comp S - P.comp R‖ ≤ ‖P.comp R‖ * (‖D‖ * ‖S‖) := by
    rw [e,norm_neg]
    exact ((P.comp R).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left (D.opNorm_comp_le S) (norm_nonneg _))
  refine ⟨h,?_⟩
  rw [mul_add,mul_one]
  linarith only [h,norm_sub_norm_le (P.comp S) (P.comp R)]

private theorem neumann [CompleteSpace F] (A : F →L[ℂ] F) (ha : ‖A‖ ≤ 1/2) :
    ∃ Q : F →L[ℂ] F, Inverts (1+A) Q ∧ ‖Q‖ ≤ 2 := by
  let u := Units.oneSub (-A) (by rw [norm_neg]; linarith)
  let Q : F →L[ℂ] F := ↑u⁻¹
  have eu : (↑u : F →L[ℂ] F) = 1+A := by unfold u; rw [Units.val_oneSub,sub_neg_eq_add]
  have h₁ : (1 + A) * Q = 1 := by rw [← eu]; exact u.val_inv
  have h₂ : Q * (1 + A) = 1 := by rw [← eu]; exact u.inv_val
  refine ⟨Q,⟨fun y => DFunLike.congr_fun h₁ y, fun y => DFunLike.congr_fun h₂ y⟩,?_⟩
  have h : ‖Q‖ ≤ 1 + ‖A‖ * ‖Q‖ := by
    have h₃ : Q = 1 - A * Q := eq_sub_of_add_eq (by rwa [add_mul,one_mul] at h₁)
    calc
      ‖Q‖ = ‖1 - A * Q‖ := congrArg norm h₃
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (norm_id_le (𝕜 := ℂ) (E := F))
        (norm_mul_le _ _))
  nlinarith only [h,mul_le_mul_of_nonneg_right ha (norm_nonneg Q)]

theorem perturb [CompleteSpace F] (hr : Inverts L R) (hd : ‖D‖ * ‖R‖ ≤ 1/2) :
    ∃ S : F →L[ℂ] E, Inverts (L+D) S ∧ ‖S‖ ≤ 2 * ‖R‖ ∧
      ‖S-R‖ ≤ 2 * ‖R‖^2 * ‖D‖ := by
  obtain ⟨Q,hQ,hq⟩ := neumann (D.comp R) ((D.opNorm_comp_le R).trans hd)
  let S := R.comp Q
  have hs : Inverts (L+D) S := by
    constructor
    · intro y
      change (L+D) (R (Q y)) = _
      rw [add_apply,hr.1]
      exact hQ.1 y
    intro x
    have e : (L+D) x = (1 + D.comp R) (L x) := by
      simp only [add_apply,one_apply,comp_apply,hr.2]
    rw [e]
    exact (congrArg R (hQ.2 (L x))).trans (hr.2 x)
  have hb : ‖S‖ ≤ 2 * ‖R‖ := by
    rw [mul_comm]
    exact (R.opNorm_comp_le Q).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
  refine ⟨S,hs,hb,?_⟩
  rw [difference hr hs,norm_neg]
  calc
    _ ≤ ‖R‖ * (‖D‖ * (2 * ‖R‖)) := (R.opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left ((D.opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left hb (norm_nonneg _))) (norm_nonneg _))
    _ = _ := by ring

/-- Quantitative form when the unperturbed inverse costs at most one
and the perturbation costs at most C/A. Applies separately to B and T.
For T the bound on P R, not P by itself, controls the weighted difference. -/
theorem conjugated [CompleteSpace F] (hr : Inverts L R) (hn : ‖R‖ ≤ 1)
    {C A : ℝ} (ha : 0 < A) (hc : 2*C ≤ A) (hd : ‖D‖ ≤ C / A)
    (P : E →L[ℂ] G) :
    ∃ S : F →L[ℂ] E, Inverts (L+D) S ∧ ‖S‖ ≤ 2 ∧
      ‖S-R‖ ≤ 2 * (C/A) ∧
      ‖P.comp S‖ ≤ 2 * ‖P.comp R‖ ∧
      ‖P.comp S - P.comp R‖ ≤ 2 * ‖P.comp R‖ * (C/A) := by
  have hc' : C/A ≤ 1/2 := (div_le_iff₀ ha).mpr (by linarith)
  have hsmall := (mul_le_of_le_one_right (norm_nonneg D) hn).trans (hd.trans hc')
  obtain ⟨S,hs,hb,he⟩ := perturb hr hsmall
  have hs' : ‖S‖ ≤ 2 := by linarith
  have hds := mul_le_mul hd hs' (norm_nonneg S) ((norm_nonneg D).trans hd)
  obtain ⟨he',hw⟩ := weighted hr hs P
  have h₂ : 2 * ‖R‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg R]
  refine ⟨S,hs,hs',he.trans (mul_le_mul h₂ hd (norm_nonneg _) (by norm_num)),?_,?_⟩
  · rw [mul_comm]
    exact hw.trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
  · refine he'.trans ?_
    rw [mul_comm 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

/-- Inverse commutator identity with a shift of the Hilbert space indices.
For equal indices this is [C,R] = -R[C,L]R. -/
theorem commute {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {K : U →L[ℂ] V} {Q : V →L[ℂ] U}
    (hr : Inverts L R) (hq : Inverts K Q) (X : E →L[ℂ] U) (Y : F →L[ℂ] V) :
    X.comp R - Q.comp Y = -(Q.comp ((Y.comp L - K.comp X).comp R)) ∧
    ‖X.comp R - Q.comp Y‖ ≤ ‖Q‖ * (‖Y.comp L - K.comp X‖ * ‖R‖) := by
  have he : X.comp R - Q.comp Y = -(Q.comp ((Y.comp L - K.comp X).comp R)) := by
    ext y
    simp only [sub_apply,comp_apply,neg_apply,map_sub,hr.1,hq.2,neg_sub]
  refine ⟨he,?_⟩
  rw [he,norm_neg]
  exact (Q.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
    ((Y.comp L - K.comp X).opNorm_comp_le R) (norm_nonneg _))

end
end OnePatch.Angular.Resolvent
