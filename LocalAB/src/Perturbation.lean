import Model
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Weak estimates for the spray terms of Section 6

Write each monomial in the order a X T^i, where X is a single
nonradial momentum (possibly the identity) and T is the radial
momentum. In [X T^i,b] = [X,b] T^i + X [T^i,b], the second term
puts X at the front. One integration by parts then suffices. This
avoids ever bounding a second nonradial derivative of the input.

The hypotheses on multipliers are estimates on the common domain
of test functions in the cell. No boundedness of any differential
operator on that space is assumed.
-/

namespace OnePatch.Perturbation
open Curvature Model Complex
open scoped InnerProductSpace
noncomputable section

variable {E R : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CommRing R] [Algebra ℂ R] {M : R →ₐ[ℂ] Module.End ℂ E}
    {h : ℝ} {T : Diff M}

abbrev Op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := Module.End ℂ E

/-- A multiplier bound on the cell. -/
def Bound (M : R →ₐ[ℂ] Op E) (a : R) (c : ℝ) := ∀ x, ‖M a x‖ ≤ c * ‖x‖

/-- One coefficient and all its ordinary radial derivatives through n. -/
def Jets (T : Diff M) (a : R) (n : ℕ) (c : ℝ) :=
  ∀ k ≤ n, Bound M ((T.d ^ k) a) c

/-- Scaled radial derivatives through n of a single input. -/
def Samples (t : Op E) (x : E) (n : ℕ) (B : ℝ) :=
  ∀ k ≤ n, ‖(t ^ k) x‖ ≤ B

variable {a b : R} {n : ℕ} {c d B : ℝ} {x w : E} {t : Op E}

theorem Jets.base (ha : Jets T a n c) : Bound M a c := by
  simpa using ha 0 (Nat.zero_le _)

theorem Jets.lower (ha : Jets T a (n+1) c) : Jets T a n c :=
  fun k hk => ha k (Nat.le_succ_of_le hk)

theorem Jets.next (ha : Jets T a (n+1) c) : Jets T (T.d a) n c := by
  intro k hk
  simpa only [pow_succ, Module.End.mul_apply] using ha (k+1) (Nat.succ_le_succ hk)

theorem Samples.base (hx : Samples t x n B) : ‖x‖ ≤ B := by
  simpa using hx 0 (Nat.zero_le _)

theorem Samples.lower (hx : Samples t x (n+1) B) : Samples t x n B :=
  fun k hk => hx k (Nat.le_succ_of_le hk)

theorem Samples.next (hx : Samples t x (n+1) B) : Samples t (t x) n B := by
  intro k hk
  simpa only [pow_succ, Module.End.mul_apply] using hx (k+1) (Nat.succ_le_succ hk)

private theorem ih_norm (hh : 0 ≤ h) : ‖-I * (h : ℂ)‖ = h := by
  rw [norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hh]

/-- Iterated product rule in a form useful when the radial order is fixed. -/
theorem radial_product (hh : 0 ≤ h) (hh' : h ≤ 1) (hc : 0 ≤ c)
    (ha : Jets T a n c) (hx : Samples (D T h) x n B) :
    ‖((D T h) ^ n) (M a x)‖ ≤ 2 ^ n * c * B := by
  induction n generalizing a x with
  | zero =>
    simpa using (ha.base x).trans (mul_le_mul_of_nonneg_left hx.base hc)
  | succ n ih =>
    have he : D T h (M a x) =
        M a (D T h x) + (-I * (h : ℂ)) • M (T.d a) x := by
      simp only [D, LinearMap.smul_apply, T.leibniz, smul_add, map_smul]
      abel
    rw [pow_succ, Module.End.mul_apply, he, map_add, map_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul, ih_norm hh]
    have h₁ := ih ha.lower hx.next
    have h₂ := ih ha.next hx.lower
    have h₃ := (mul_le_of_le_one_left (norm_nonneg _) hh').trans h₂
    exact (add_le_add h₁ h₃).trans_eq (by ring)

/-- The entire radial commutator has the factor h, uniformly in the cell. -/
theorem radial_comm (hh : 0 ≤ h) (hh' : h ≤ 1) (hc : 0 ≤ c)
    (ha : Jets T a n c) (hx : Samples (D T h) x n B) :
    ‖Curvature.comm ((D T h) ^ n) (M a) x‖ ≤ h * 2 ^ n * c * B := by
  induction n generalizing x with
  | zero =>
    have hb := (norm_nonneg _).trans hx.base
    simp only [pow_zero, Curvature.comm, one_mul, mul_one, sub_self, LinearMap.zero_apply, norm_zero]
    positivity
  | succ n ih =>
    have he : Curvature.comm (D T h ^ (n + 1)) (M a) x =
        Curvature.comm (D T h ^ n) (M a) (D T h x) +
          (-I * (h : ℂ)) • (D T h ^ n) (M (T.d a) x) := by
      have hprod := LinearMap.congr_fun (cDM T a h) x
      simp only [Curvature.comm, Module.End.mul_apply, LinearMap.sub_apply,
        LinearMap.smul_apply] at hprod
      rw [pow_succ]
      simp only [Curvature.comm, LinearMap.sub_apply, Module.End.mul_apply,
        sub_eq_iff_eq_add.mp hprod, map_add, map_smul]
      abel
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_smul, ih_norm hh]
    exact (add_le_add (ih ha.lower hx.next)
      (mul_le_mul_of_nonneg_left (radial_product hh hh' hc ha.next hx.lower) hh)).trans_eq
        (by ring)

/-- X is a single symmetric momentum, or the identity for pure radial terms. -/
structure Direction (M : R →ₐ[ℂ] Op E) (h : ℝ) where
  op : Op E
  d : Module.End ℂ R
  sym : Sym op
  rule : ∀ b, Curvature.comm op (M b) = (-I * (h : ℂ)) • M (d b)

def momentum (X : Diff M) (hs : Sym (D X h)) : Direction M h :=
  ⟨D X h, X.d, hs, fun b => cDM X b h⟩

def unitDir (M : R →ₐ[ℂ] Op E) (h : ℝ) : Direction M h where
  op := 1
  d := 0
  sym _ _ := rfl
  rule b := by simp [Curvature.comm]

namespace Direction
variable (X : Direction M h)

/-- Integration by parts across a possibly complex multiplier. -/
theorem weak (hh : 0 ≤ h) (hh' : h ≤ 1) (hc : 0 ≤ c) (ha : Bound M a c)
    (hda : Bound M (X.d a) c) (hw : ‖w‖ ≤ B) (hxw : ‖X.op w‖ ≤ B) (v : E) :
    ‖⟪M a (X.op v), w⟫_ℂ‖ ≤ 2 * c * B * ‖v‖ := by
  have he := LinearMap.congr_fun (X.rule a) v
  simp only [Curvature.comm, Module.End.mul_apply, LinearMap.sub_apply,
    LinearMap.smul_apply] at he
  rw [show M a (X.op v) = X.op (M a v) - (-I * (h : ℂ)) • M (X.d a) v by
    rw [← he]; abel, inner_sub_left, X.sym]
  apply (norm_sub_le _ _).trans
  have h₁ := (norm_inner_le_norm (𝕜 := ℂ) (M a v) (X.op w)).trans
    (mul_le_mul (ha v) hxw (norm_nonneg _) (by positivity))
  have h₂ := norm_inner_le_norm (𝕜 := ℂ) ((-I * (h : ℂ)) • M (X.d a) v) w
  rw [norm_smul, ih_norm hh] at h₂
  have h₃ := (mul_le_of_le_one_left (norm_nonneg _) hh').trans (hda v)
  exact (add_le_add h₁ (h₂.trans (mul_le_mul h₃ hw (norm_nonneg _)
    (by positivity)))).trans_eq (by ring)

/-- The radial and nonradial pieces of [X T^n, b]. -/
theorem mixed (hh : 0 ≤ h) (hh' : h ≤ 1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha : Bound M a c) (hda : Bound M (X.d a) c)
    (hb : Jets T b n d) (hdb : Bound M (X.d b) d)
    (hw : ‖w‖ ≤ B) (hxw : ‖X.op w‖ ≤ B) (hx : Samples (D T h) x n B) :
    ‖⟪M a (Curvature.comm (X.op * D T h ^ n) (M b) x), w⟫_ℂ‖ ≤
      h * ((1 + 2 * 2 ^ n) * c * d * B ^ 2) := by
  have hB := (norm_nonneg _).trans hw
  have he : Curvature.comm (X.op * D T h ^ n) (M b) =
      Curvature.comm X.op (M b) * D T h ^ n +
        X.op * Curvature.comm (D T h ^ n) (M b) := by
    simp only [Curvature.comm, sub_mul, mul_sub, mul_assoc]
    abel
  rw [he, X.rule, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply,
    LinearMap.smul_apply, map_add, inner_add_left]
  apply (norm_add_le _ _).trans
  have h₁ := norm_inner_le_norm (𝕜 := ℂ)
    (M a ((-I * (h : ℂ)) • M (X.d b) ((D T h ^ n) x))) w
  have h₂ := ha ((-I * (h : ℂ)) • M (X.d b) ((D T h ^ n) x))
  rw [norm_smul, ih_norm hh] at h₂
  have h₃ := (hdb ((D T h ^ n) x)).trans (mul_le_mul_of_nonneg_left (hx n le_rfl) hd)
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ hh) hc)
  have h₅ := h₁.trans (mul_le_mul h₄ hw (norm_nonneg _) (by positivity))
  have h₆ := (X.weak hh hh' hc ha hda hw hxw _).trans
    (mul_le_mul_of_nonneg_left (radial_comm hh hh' hd hb hx) (by positivity))
  exact (add_le_add h₅ h₆).trans_eq (by ring)

end Direction

/-- A form estimate with the semiclassical factor h kept separate. -/
def Cost (w : E) (h : ℝ) (F G : Op E) (r : ℝ) :=
  ‖⟪Curvature.comm F G w, w⟫_ℂ‖ ≤ h * r

namespace Cost
variable {F G K : Op E} {r s : ℝ}

theorem flip (hc : Cost w h F G r) : Cost w h G F r := by
  unfold Cost
  rw [show Curvature.comm G F = -Curvature.comm F G by simp [Curvature.comm],
    LinearMap.neg_apply, inner_neg_left, norm_neg]
  exact hc

theorem add (hf : Cost w h F K r) (hg : Cost w h G K s) : Cost w h (F + G) K (r+s) := by
  have he : Curvature.comm (F + G) K = Curvature.comm F K + Curvature.comm G K := by
    simp only [Curvature.comm, add_mul, mul_add]
    abel
  unfold Cost
  rw [he, LinearMap.add_apply, inner_add_left, mul_add]
  exact (norm_add_le _ _).trans (add_le_add hf hg)

theorem sum {ι : Type*} [Fintype ι] {f : ι → Op E} {b : ι → ℝ}
    (hf : ∀ j, Cost w h (f j) K (b j)) : Cost w h (∑ j, f j) K (∑ j, b j) := by
  unfold Cost
  simp only [Curvature.comm, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    LinearMap.sum_apply, sum_inner]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hf j)

/-- D_S occurs only with constant coefficient. Its commutator requires
no bound for D_S w. This also handles each transverse commutator [D_Z,P]. -/
theorem strong (X : Direction M h) (hh : 0 ≤ h) (hc : 0 ≤ c)
    (hda : Bound M (X.d a) c) (hxf : Commute X.op F)
    (hf : ‖F w‖ ≤ B) : ‖Curvature.comm X.op (M a * F) w‖ ≤ h * (c * B) := by
  have he : Curvature.comm X.op (M a * F) = Curvature.comm X.op (M a) * F := by
    rw [Curvature.comm, Curvature.comm, sub_mul, mul_assoc, mul_assoc, mul_assoc, hxf.eq]
  rw [he, X.rule, Module.End.mul_apply, LinearMap.smul_apply, norm_smul, ih_norm hh]
  exact mul_le_mul_of_nonneg_left ((hda _).trans (mul_le_mul_of_nonneg_left hf hc)) hh

theorem single (X : Direction M h) (hh : 0 ≤ h) (hc : 0 ≤ c)
    (hda : Bound M (X.d a) c) (hxf : Commute X.op F) (hw : ‖w‖ ≤ B)
    (hf : ‖F w‖ ≤ B) : Cost w h X.op (M a * F) (c * B ^ 2) := by
  unfold Cost
  apply (norm_inner_le_norm _ _).trans
  have hB := (norm_nonneg _).trans hw
  exact (mul_le_mul (strong X hh hc hda hxf hf) hw
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Weak commutator bound for a pair of monomials with one optional
nonradial derivative each. Coefficients need only the indicated derivatives. -/
theorem pair (X Y : Direction M h) {i j : ℕ} (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hxy : Commute X.op Y.op) (hxt : Commute X.op (D T h)) (hyt : Commute Y.op (D T h))
    (ha : Jets T a j c) (hxa : Bound M (X.d a) c) (hya : Bound M (Y.d a) c)
    (hb : Jets T b i d) (hxb : Bound M (X.d b) d) (hyb : Bound M (Y.d b) d)
    (hw : ‖w‖ ≤ B) (hx : Samples (D T h) (X.op w) (i+j) B)
    (hy : Samples (D T h) (Y.op w) (i+j) B) :
    Cost w h (M a * (X.op * D T h ^ i)) (M b * (Y.op * D T h ^ j))
      ((2 + 2 * 2 ^ i + 2 * 2 ^ j) * c * d * B ^ 2) := by
  let U := X.op * D T h ^ i
  let V := Y.op * D T h ^ j
  have huv : Commute U V :=
    (hxy.mul_right (hxt.pow_right j)).mul_left
      ((hyt.symm.pow_left i).mul_right (Commute.pow_pow_self _ _ _))
  have hab : M a * M b = M b * M a := by rw [← map_mul, ← map_mul, mul_comm]
  have he : Curvature.comm (M a * U) (M b * V) =
      M a * Curvature.comm U (M b) * V - M b * Curvature.comm V (M a) * U := by
    have he' : M a * (M b * (U * V)) = M b * (M a * (V * U)) := by
      rw [← mul_assoc, hab, mul_assoc, huv.eq]
    simp only [Curvature.comm, mul_sub, sub_mul, mul_assoc]
    rw [he']
    abel
  have hv : Samples (D T h) (V w) i B := by
    intro k hk
    unfold V
    rw [(hyt.pow_right j).eq, Module.End.mul_apply, ← Module.End.mul_apply, ← pow_add]
    exact hy _ (Nat.add_le_add_right hk j)
  have hu : Samples (D T h) (U w) j B := by
    intro k hk
    unfold U
    rw [(hxt.pow_right i).eq, Module.End.mul_apply, ← Module.End.mul_apply, ← pow_add]
    exact hx _ (by omega)
  unfold Cost
  rw [he, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, inner_sub_left]
  have h₁ := X.mixed hh hh' hc hd ha.base hxa hb hxb hw hx.base hv
  have h₂ := Y.mixed hh hh' hd hc hb.base hyb ha hya hw hy.base hu
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Cost

end
end OnePatch.Perturbation
#print axioms OnePatch.Perturbation.radial_comm
#print axioms OnePatch.Perturbation.Direction.weak
#print axioms OnePatch.Perturbation.Cost.single
#print axioms OnePatch.Perturbation.Cost.pair
