import Curvature
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
Cutoff estimates for the scaled spray. The weight W always acts on the left.
There is no differentiation of W. Direction derivatives, and multiplication
by r before radial differentiation, are handled separately.
-/
namespace OnePatch.Cutoff
open Curvature Complex
noncomputable section

variable {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CommRing R] [Algebra ℂ R] {M : R →ₐ[ℂ] Module.End ℂ E}
    {h B : ℝ} {T X : Diff M} {w : E} {a χ : R} {n : ℕ}

abbrev Op (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := Module.End ℂ E

def D (T : Diff M) (h : ℝ) : Op E := (-I * (h : ℂ)) • T.op

theorem product (T : Diff M) (h : ℝ) (a : R) (w : E) :
    D T h (M a w) = M a (D T h w) + (-I * (h : ℂ)) • M (T.d a) w := by
  simp only [D,LinearMap.smul_apply,T.leibniz,smul_add,map_smul,add_comm]

theorem bracket (T : Diff M) (h : ℝ) (χ : R) :
    comm (D T h) (M χ) = (-I * (h : ℂ)) • M (T.d χ) := by
  ext w
  simp only [Curvature.comm,LinearMap.sub_apply,Module.End.mul_apply,product,
    LinearMap.smul_apply,add_sub_cancel_left]

theorem power_rule (T : Diff M) (h : ℝ) (χ : R) (n : ℕ) (w : E) :
    comm (D T h ^ (n+1)) (M χ) w =
      comm (D T h ^ n) (M χ) (D T h w) +
        (-I * (h : ℂ)) • (D T h ^ n) (M (T.d χ) w) := by
  simp only [Curvature.comm,pow_succ,LinearMap.sub_apply,Module.End.mul_apply,product,map_add,map_smul]
  abel

private theorem norm_scale (hh : 0 ≤ h) : ‖-I * (h : ℂ)‖ = h := by
  rw [norm_mul,norm_neg,norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg hh]

/-- Weighted norms of individual products supported on the collar.
The multiplier a will be a derivative of χ. -/
def Jets (W : Op E) (T : Diff M) (h : ℝ) (a : R) (w : E) (n : ℕ) (B : ℝ) :=
  ∀ i j : ℕ, i+j ≤ n → ‖W (M ((T.d ^ i) a) ((D T h ^ j) w))‖ ≤ B

variable {W : Op E}

theorem Jets.next (p : Jets W T h a w (n+1) B) :
    Jets W T h a (D T h w) n B := by
  intro i j hij
  have hp := p i (j+1) (by omega)
  rw [pow_succ, Module.End.mul_apply] at hp
  exact hp

theorem Jets.diff (p : Jets W T h a w (n+1) B) :
    Jets W T h (T.d a) w n B := by
  intro i j hij
  have hp := p (i+1) j (by omega)
  rw [pow_succ, Module.End.mul_apply] at hp
  exact hp

theorem Jets.lower (p : Jets W T h a w (n+1) B) :
    Jets W T h a w n B := fun i j hij => p i j (by omega)

theorem Jets.product (p : Jets W T h a w n B) (hh : 0 ≤ h) (ht : h ≤ 1) :
    ‖W ((D T h ^ n) (M a w))‖ ≤ 2 ^ n * B := by
  induction n generalizing w a with
  | zero => simpa using p 0 0 le_rfl
  | succ n ih =>
    rw [pow_succ,Module.End.mul_apply,Cutoff.product,map_add,map_smul,map_add,map_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_scale hh]
    exact (add_le_add (ih p.next)
      ((mul_le_of_le_one_left (norm_nonneg _) ht).trans (ih p.diff))).trans_eq (by ring)

/-- Every term of the commutator contains at least one radial derivative
of χ and at least one h. -/
theorem Jets.commutator (p : Jets W T h (T.d χ) w n B)
    (hh : 0 ≤ h) (ht : h ≤ 1) (hb : 0 ≤ B) :
    ‖W (comm (D T h ^ n) (M χ) w)‖ ≤ h * (2 ^ n * B) := by
  induction n generalizing w with
  | zero =>
    simp only [Curvature.comm,pow_zero,one_mul,mul_one,sub_self,LinearMap.zero_apply,map_zero,norm_zero]
    positivity
  | succ n ih =>
    rw [power_rule,map_add,map_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_scale hh]
    exact (add_le_add (ih p.next)
      (mul_le_mul_of_nonneg_left (p.lower.product hh ht) hh)).trans_eq (by ring)


/-- A bound on multiplication, evaluated after the same weight in both norms. -/
def Mult (W : Op E) (a : R) (C : ℝ) : Prop := ∀ v, ‖W (M a v)‖ ≤ C * ‖W v‖

variable {F G : Op E} {C C' : ℝ}

/-- Cost of one summand, after factoring out h and the common collar bound B. -/
def Cost (W : Op E) (χ : R) (w : E) (h B : ℝ) (F : Op E) (C : ℝ) : Prop :=
    ‖W (Curvature.comm F (M χ) w)‖ ≤ h * (C * B)

theorem Cost.radial (p : Jets W T h (T.d χ) w n B) (hh : 0 ≤ h)
    (ht : h ≤ 1) (hb : 0 ≤ B) :
    Cost (M := M) W χ w h B (D T h ^ n) (2^n) := p.commutator hh ht hb

theorem Cost.base (p : ‖W (M (X.d χ) w)‖ ≤ B) (hh : 0 ≤ h) :
    Cost (M := M) W χ w h B (D X h) 1 := by
  rw [Cost,bracket,LinearMap.smul_apply,map_smul,norm_smul,norm_scale hh,one_mul]
  exact mul_le_mul_of_nonneg_left p hh

theorem mixed_rule (T X : Diff M) (h : ℝ) (χ : R) (n : ℕ) (w : E) :
    Curvature.comm (D T h ^ n * D X h) (M χ) w =
      Curvature.comm (D T h ^ n) (M χ) (D X h w) +
      (-I * (h : ℂ)) • (D T h ^ n) (M (X.d χ) w) := by
  simp only [Curvature.comm,LinearMap.sub_apply,Module.End.mul_apply,product,map_add,map_smul]
  abel

/-- T^n D_X. Used for −T D_Y and the g(T)·D_u terms.
There are no assumptions on second derivatives in u or Y. -/
theorem Cost.mixed (p : Jets W T h (T.d χ) (D X h w) n B)
    (q : Jets W T h (X.d χ) w n B)
    (hh : 0 ≤ h) (ht : h ≤ 1) (hb : 0 ≤ B) :
    Cost (M := M) W χ w h B (D T h ^ n * D X h) (2^(n+1)) := by
  rw [Cost,mixed_rule,map_add,map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_scale hh]
  exact (add_le_add (p.commutator hh ht hb)
    (mul_le_mul_of_nonneg_left (q.product hh ht) hh)).trans_eq (by ring)

theorem Cost.left (p : Cost (M := M) W χ w h B F C) (q : Mult (M := M) W a C') (hc : 0 ≤ C') :
    Cost (M := M) W χ w h B (M a * F) (C' * C) := by
  have he : Curvature.comm (M a * F) (M χ) = M a * Curvature.comm F (M χ) := by
    have hc' : M χ * M a = M a * M χ := by rw [← map_mul,mul_comm,map_mul]
    rw [Curvature.comm,Curvature.comm,mul_sub,mul_assoc,← mul_assoc (M χ),hc',mul_assoc]
  rw [Cost,he,Module.End.mul_apply]
  exact (q _).trans ((mul_le_mul_of_nonneg_left p hc).trans_eq (by ring))

theorem Cost.add (p : Cost (M := M) W χ w h B F C) (q : Cost (M := M) W χ w h B G C') :
    Cost (M := M) W χ w h B (F + G) (C + C') := by
  have he : Curvature.comm (F + G) (M χ) =
      Curvature.comm F (M χ) + Curvature.comm G (M χ) := by
    simp only [Curvature.comm,add_mul,mul_add]
    abel
  rw [Cost,he,LinearMap.add_apply,map_add]
  exact (norm_add_le _ _).trans ((add_le_add p q).trans_eq (by ring))

theorem Cost.sum {ι : Type*} [Fintype ι] {f : ι → Op E} {c : ι → ℝ}
    (p : ∀ i, Cost (M := M) W χ w h B (f i) (c i)) :
    Cost (M := M) W χ w h B (∑ i, f i) (∑ i, c i) := by
  simp only [Cost,Curvature.comm,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,
    LinearMap.sum_apply,map_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => p i)

theorem Cost.residual (p : Cost (M := M) W χ w h B F C) (hw : F w = 0) :
    ‖W (F (M χ w))‖ ≤ h * (C * B) := by
  simpa only [Cost,Curvature.comm,LinearMap.sub_apply,Module.End.mul_apply,hw,map_zero,
    sub_zero] using p


/-- For the q term the multiplication by r takes place first.
T^n r = r T^n - ihn T^(n−1) with no further terms. -/
theorem radial_coordinate (T : Diff M) (h : ℝ) {r : R} (hr : T.d r = 1)
    (n : ℕ) (v : E) :
    (D T h ^ (n+1)) (M r v) =
      M r ((D T h ^ (n+1)) v) +
      ((-I * (h : ℂ)) * ((n+1:ℕ) : ℂ)) • (D T h ^ n) v := by
  induction n generalizing v with
  | zero => simp [product,hr]
  | succ n ih =>
    rw [pow_succ _ (n+1),Module.End.mul_apply,product,hr,map_one,Module.End.one_apply,
      map_add,map_smul,ih]
    simp only [pow_succ,Module.End.mul_apply,Nat.cast_add,Nat.cast_one,mul_add,
      add_smul,mul_one,add_assoc]

theorem Cost.radialTimes (p : Jets W T h (T.d χ) w n B) {r : R}
    (hr : T.d r = 1) (hm : Mult (M := M) W r 2)
    (hh : 0 ≤ h) (ht : h ≤ 1) (hb : 0 ≤ B) :
    Cost (M := M) W χ w h B (D T h ^ n * M r) ((2 + n) * 2^n) := by
  have e : M r * M χ = M χ * M r := by rw [← map_mul,mul_comm,map_mul]
  cases n with
  | zero =>
    simp only [Cost,pow_zero,one_mul,Curvature.comm,e,sub_self,LinearMap.zero_apply,
      map_zero,norm_zero]
    positivity
  | succ n =>
    have he : Curvature.comm (D T h ^ (n+1) * M r) (M χ) w =
        M r (Curvature.comm (D T h ^ (n+1)) (M χ) w) +
        ((-I * (h : ℂ)) * ((n+1:ℕ) : ℂ)) • Curvature.comm (D T h ^ n) (M χ) w := by
      have he' (u : E) : M r (M χ u) = M χ (M r u) := LinearMap.congr_fun e u
      simp only [Curvature.comm,LinearMap.sub_apply,Module.End.mul_apply,radial_coordinate T h hr,
        map_add,map_smul,map_sub,smul_sub]
      simp only [he']
      abel
    rw [Cost,he,map_add,map_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_mul,norm_scale hh,Complex.norm_natCast]
    have h₁ := (hm _).trans (mul_le_mul_of_nonneg_left (p.commutator hh ht hb)
        (by norm_num : (0:ℝ) ≤ 2))
    have h₂ := mul_le_mul_of_nonneg_left (p.lower.commutator hh ht hb)
      (by positivity : 0 ≤ h * ((n+1:ℕ):ℝ))
    apply (add_le_add h₁ h₂).trans
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right
      (show h ≤ 2 by linarith) (show 0 ≤ ((n+1:ℕ):ℝ) * h * (2:ℝ)^n * B by positivity)]


/-- The monomials in the actual operator. The sign of the power of T
and the scalar prefactors are absorbed in q, g, and c. The exact degrees
in T are at most three, two, and two, respectively. -/
structure Spray (ι : Type*) (M : R →ₐ[ℂ] Op E) where
  S : Diff M
  Y : Diff M
  T : Diff M
  Z : ι → Diff M
  U : ι → Diff M
  b : ι → R
  q : Fin 4 → R
  g : ι × Fin 3 → R
  c : Fin 3 → R
  r : R
  radial : T.d r = 1

namespace Spray
variable {ι : Type*} [Fintype ι] (s : Spray ι M)

def operator (h : ℝ) :=
  D s.S h + (-1:ℂ) • (D s.T h ^ 1 * D s.Y h) +
  (∑ i, M (s.b i) * D (s.Z i) h) +
  (∑ j, M (s.q j) * (D s.T h ^ j.val * M s.r)) +
  (∑ p, M (s.g p) * (D s.T h ^ p.2.val * D (s.U p.1) h)) +
  (∑ j, M (s.c j) * (D s.T h ^ j.val))

/-- All bounds on coefficients are on the physical cell. -/
structure Coeff (W : Op E) (C : ℝ) : Prop where
  pos : 0 ≤ C
  radial : Mult (M := M) W s.r 2
  b : ∀ i, Mult (M := M) W (s.b i) C
  q : ∀ i, Mult (M := M) W (s.q i) C
  g : ∀ i, Mult (M := M) W (s.g i) C
  c : ∀ i, Mult (M := M) W (s.c i) C

/-- The required data on the cutoff collars. No β derivatives and no
control of Z derivatives of w occur in the spray commutator. -/
structure Collar (W : Op E) (χ : R) (h : ℝ) (w : E) (B : ℝ) : Prop where
  pos : 0 ≤ B
  S : ‖W (M (s.S.d χ) w)‖ ≤ B
  Z : ∀ i, ‖W (M ((s.Z i).d χ) w)‖ ≤ B
  Y : Jets W s.T h (s.Y.d χ) w 1 B
  TY : Jets W s.T h (s.T.d χ) (D s.Y h w) 1 B
  radial : ∀ n ≤ 3, Jets W s.T h (s.T.d χ) w n B
  U : ∀ i, ∀ n ≤ 2, Jets W s.T h ((s.U i).d χ) w n B
  TU : ∀ i, ∀ n ≤ 2, Jets W s.T h (s.T.d χ) (D (s.U i) h w) n B

def constant (ι : Type*) [Fintype ι] (C : ℝ) :=
  (1:ℝ) + 2^(1+1:ℕ) + (∑ _i : ι, C * 1) +
    (∑ j : Fin 4, C * ((2 + (j.val:ℝ)) * 2^j.val)) +
    (∑ p : ι × Fin 3, C * 2^(p.2.val+1)) +
    (∑ j : Fin 3, C * 2^j.val)

private theorem negate (p : Cost (M := M) W χ w h B F C) :
    Cost (M := M) W χ w h B ((-1:ℂ) • F) C := by
  have e : Curvature.comm ((-1:ℂ) • F) (M χ) = -Curvature.comm F (M χ) := by
    simp only [neg_smul,one_smul,Curvature.comm,neg_mul,mul_neg]
    abel
  rw [Cost,e,LinearMap.neg_apply,map_neg,norm_neg]
  exact p

theorem residual (hh : 0 ≤ h) (ht : h ≤ 1) (hc : s.Coeff W C)
    (hb : s.Collar W χ h w B) (hw : s.operator h w = 0) :
    ‖W (s.operator h (M χ w))‖ ≤ h * (constant ι C * B) := by
  apply Cost.residual _ hw
  unfold operator constant
  refine Cost.add (Cost.add (Cost.add (Cost.add (Cost.add ?_ ?_) ?_) ?_) ?_) ?_
  · exact Cost.base hb.S hh
  · exact negate (Cost.mixed hb.TY hb.Y hh ht hb.pos)
  · exact Cost.sum fun i => (Cost.base (hb.Z i) hh).left (hc.b i) hc.pos
  · exact Cost.sum fun j => (Cost.radialTimes (hb.radial _ (by omega)) s.radial hc.radial
      hh ht hb.pos).left (hc.q j) hc.pos
  · exact Cost.sum fun p => (Cost.mixed (hb.TU _ _ (by omega)) (hb.U _ _ (by omega))
      hh ht hb.pos).left (hc.g p) hc.pos
  · exact Cost.sum fun j => (Cost.radial (hb.radial _ (by omega)) hh ht hb.pos).left (hc.c j) hc.pos

end Spray

end
end OnePatch.Cutoff
