import CutoffTheorem

/-! Exact normal ordering in the concrete spray. A path records which
radial momenta remain on the input. A false bit retains *both* the
derivative of the current coefficient and the shift of the momentum.
The expansion therefore works for variable weights and for the radial
coordinate on the right of the polynomial. -/
namespace OnePatch.Physical.Normal
open Concrete MeasureTheory Cutoff Curvature Complex
noncomputable section

abbrev Path (n : ℕ) := Fin n → Bool

def degree : {n : ℕ} → Path n → ℕ
  | 0, _ => 0
  | n+1, p => if p 0 then degree (n := n) (Fin.tail p) + 1 else degree (n := n) (Fin.tail p)

theorem degree_le {n : ℕ} (p : Path n) : degree p ≤ n := by
  induction n with
  | zero => simp [degree]
  | succ n ih =>
    have h := ih (Fin.tail p)
    rw [degree]
    split <;> omega

theorem sum_paths {n : ℕ} {A : Type*} [AddCommMonoid A] (f : Path (n+1) → A) :
    ∑ p, f p = ∑ p : Path n,
      (f (Fin.cons true p) + f (Fin.cons false p)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f,
    Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_add_distrib]
  rfl

section Algebra
variable {R E : Type*} [CommRing R] [Algebra ℂ R] [AddCommGroup E] [Module ℂ E]

def step (h : ℝ) (d : Module.End ℂ R) (w b : R) :=
  w * b + (-I * (h:ℂ)) • d b

def coeff (h : ℝ) (d : Module.End ℂ R) (w b : R) : {n : ℕ} → Path n → R
  | 0, _ => b
  | n+1, p =>
      let a := coeff h d w b (n := n) (Fin.tail p)
      if p 0 then a else step h d w a

variable {M : R →ₐ[ℂ] Module.End ℂ E} (T : Diff M) (h : ℝ)

theorem reorder (w b : R) :
    (Model.D T h + M w) * M b =
      M b * Model.D T h + M (step h T.d w b) := by
  have he := Model.cDM T b h
  rw [Curvature.comm] at he
  rw [add_mul,step,map_add,map_smul,map_mul,sub_eq_iff_eq_add.mp he]
  abel

theorem power (w b : R) (n : ℕ) :
    (Model.D T h + M w) ^ n * M b =
     ∑ p : Path n, M (coeff h T.d w b p) * Model.D T h ^ degree p := by
  induction n with
  | zero => simp [degree, coeff]
  | succ n ih =>
    rw [pow_succ',mul_assoc,ih,Finset.mul_sum,sum_paths]
    apply Finset.sum_congr rfl
    intro p _
    rw [← mul_assoc,reorder,add_mul,mul_assoc,← pow_succ']
    simp only [degree, coeff, Fin.cons_zero, Fin.tail_cons, if_true, Bool.false_eq_true,
      if_false]

theorem with_direction {Y : Module.End ℂ E} (hy : Commute (Model.D T h) Y)
    (w a b : R) (n : ℕ) :
    M a * ((Model.D T h + M w)^n * (M b * Y)) =
      ∑ p : Path n, M (a * coeff h T.d w b p) * (Y * Model.D T h ^ degree p) := by
  rw [← mul_assoc _ (M b), power,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [mul_assoc (M (coeff _ _ _ _ _)),(hy.pow_left _).eq,map_mul,mul_assoc]

theorem bare_order (a b : R) (n : ℕ) :
    M a * (Model.D T h ^ n * M b) =
      ∑ p : Path n, M (a * coeff h T.d 0 b p) * (1 * Model.D T h ^ degree p) := by
  simpa only [one_mul,map_zero, add_zero,mul_one] using
    with_direction T h (Commute.one_right _) 0 a b n

end Algebra
end
end OnePatch.Physical.Normal
