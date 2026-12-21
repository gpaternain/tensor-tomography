import WordRules

namespace OnePatch.Angular.Calculus
open Filter
noncomputable section

variable {Ω R D : Type*} [Ring R] [AddCommGroup D]
variable {C : Scale Ω R D} {Y : R} {L : Letters C Y}
    {g h : Grade} {P Q : R}
variable [StarRing R]

/-- Norming duality on the test space suffices. This includes the
half-power shift in duality for M, and only uses |t| ≤ 1. -/
structure Dual (C : Scale Ω R D) where
  pair : Ω → D → D → ℝ
  adj : ∀ ω (P : R) u v, pair ω (C.act ω (star P) u) v = pair ω u (C.act ω P v)
  cauchy : ∀ ω b j t u v, -1 ≤ t → t ≤ 1 →
    |pair ω u v| ≤ C.n ω b j t u * C.n ω (-1-b) (-j) (-t) v
  norming : ∀ ω b j t u r, -1 ≤ t → t ≤ 1 → 0 ≤ r →
    (∀ v, |pair ω u v| ≤ r * C.n ω (-1-b) (-j) (-t) v) → C.n ω b j t u ≤ r

theorem Bound.adjoint (H : Dual C) (hp : Bound C g P) : Bound C g (star P) := by
  intro b j t ht ht'
  obtain ⟨K,hK,f⟩ := hp (-1-(b-g.1)) (-(j-g.2.1)) (-(t-g.2.2.1)) (by omega) (by omega)
  refine ⟨K,hK,?_⟩
  filter_upwards [f] with ω hω
  intro v
  apply H.norming ω _ _ _ _ _ ht' (by omega)
    (mul_nonneg (mul_nonneg hK (pow_nonneg (C.pos ω) _)) (C.nn ..))
  intro w
  rw [H.adj]
  refine (H.cauchy ω b j t v (C.act ω P w) (by omega) ht).trans ?_
  have a := hω w
  rw [show -1-(b-g.1)-g.1 = -1-b by omega,
    show -(j-g.2.1)-g.2.1 = -j by omega,
    show -(t-(g.2.2.1 : ℤ))-g.2.2.1 = -t by omega] at a
  exact (mul_le_mul_of_nonneg_left a (C.nn ..)).trans_eq (by ring)

def StarLetters (L : Letters C Y) : Prop :=
  ∀ {g P}, L.atom g P → Word L g (star P)

theorem Word.adjoint (H : Dual C) (hs : StarLetters L) (hp : Word L g P) :
    Word L g (star P) := by
  induction hp with
  | letter h => exact hs h
  | one => rw [star_one]; exact .one
  | zero _ => rw [star_zero]; exact .zero _
  | add _ _ f r => rw [star_add]; exact f.add r
  | neg _ f => rw [star_neg]; exact f.neg
  | mul _ _ f r => rw [star_mul, add_comm]; exact r.mul f
  | raise _ e f => exact f.raise e
  | @fraction g a b z _ h₁ h₂ hz u v f =>
    have tz (x : R) : star z * x = x * star z := by
      simpa using congrArg star (hz (star x)).symm
    have w := v.adjoint H
    rw [star_mul, ← tz] at w ⊢
    exact .fraction f (by simpa using congrArg star h₂) (by simpa using congrArg star h₁)
      tz (u.adjoint H) w

end
end OnePatch.Angular.Calculus
