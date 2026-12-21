import OpGrade

namespace OnePatch.Angular.Calculus
open Filter
noncomputable section

variable {Ω R D : Type*} [Ring R] [AddCommGroup D]

def bracket (P Q : R) := P*Q - Q*P
abbrev gain : Grade := (0,-1,0,0)
abbrev drift : Grade := (0,0,1,0)
abbrev denom : Grade := (0,2,0,0)
abbrev resol : Grade := (0,-2,0,0)
abbrev mass : Grade := (1,0,0,0)
abbrev tiny : Grade := (0,0,0,1)

/-- Only differential letters need primitive commutator bounds. -/
structure Letters (C : Scale Ω R D) (Y : R) where
  atom : Grade → R → Prop
  bound : ∀ {g P}, atom g P → Bound C g P
  pair : ∀ {g h P Q}, atom g P → atom h Q → Bound C (g+h+gain) (bracket P Q)
  move : ∀ {g P}, atom g P → Bound C (g+drift) (bracket P Y)

variable {C : Scale Ω R D} {Y : R}

/-- z is a scalar family, for example Nκ. It stays attached to the
first inverse in the commutator. No size bound on z alone is used. -/
inductive Word (L : Letters C Y) : Grade → R → Prop where
  | letter {g P} : L.atom g P → Word L g P
  | one : Word L 0 1
  | zero (g) : Word L g 0
  | add {g P Q} : Word L g P → Word L g Q → Word L g (P+Q)
  | neg {g P} : Word L g P → Word L g (-P)
  | mul {g h P Q} : Word L g P → Word L h Q → Word L (g+h) (P*Q)
  | raise {g h P} : Word L g P → Raises g h → Word L h P
  | fraction {g P Q z} : Word L denom P → P*Q = 1 → Q*P = 1 →
      (∀ x, z*x = x*z) → Bound C resol Q → Bound C g (z*Q) → Word L g (z*Q)

variable {L : Letters C Y} {g h : Grade} {P Q : R}

theorem Word.sub (hp : Word L g P) (hq : Word L g Q) : Word L g (P-Q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem Word.bound (hp : Word L g P) : Bound C g P := by
  induction hp with
  | letter h => exact L.bound h
  | one => exact Bound.one C
  | zero _ => exact Bound.zero C _
  | add _ _ a b => exact a.add b
  | neg _ a => exact a.neg
  | mul _ _ a b => exact a.mul b
  | raise _ e a => exact a.raise e
  | fraction _ _ _ _ _ hz _ => exact hz

theorem Word.inverse (hp : Word L denom P) (hpq : P*Q = 1) (hqp : Q*P = 1)
    (hq : Bound C resol Q) : Word L resol Q := by
  have e : Word L resol (1*Q) := .fraction hp hpq hqp (fun x => by simp) hq (by simpa using hq)
  rwa [one_mul] at e

theorem bracket_fraction {z : R} (hpq : P*Q = 1) (hqp : Q*P = 1)
    (hz : ∀ x, z*x = x*z) (x : R) :
    bracket (z*Q) x = -(z*Q*bracket P x*Q) := by
  unfold bracket
  rw [mul_sub, sub_mul, ← mul_assoc (z*Q) P, ← mul_assoc (z*Q) x, mul_assoc z Q P, hqp, mul_one,
      mul_assoc (z*Q*x) P Q, hpq, mul_one, neg_sub, ← mul_assoc x z Q, hz x]

end
end OnePatch.Angular.Calculus
