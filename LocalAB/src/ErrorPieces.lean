import RatioWords
import BasicLetters

namespace OnePatch.Angular.Calculus
open Filter
noncomputable section

variable {Ω R D : Type*} [Ring R] [AddCommGroup D]
variable {C : Scale Ω R D} {Y : R} {L : Letters C Y}
    {g h : Grade} {P Q : R}

/-- The scalar 1/2 as a central operator. -/
structure Half (L : Letters C Y) [StarRing R] (u : R) : Prop where
  word : Word L 0 u
  twice : u+u = 1
  sym : star u = u
  scalar : ∀ a, u*a = a*u

def plus [StarRing R] (u a : R) := u*(a+star a)
def minus [StarRing R] (u a : R) := u*(a-star a)

variable [StarRing R] {u : R}

theorem Half.split (h : Half L u) (x : R) : plus u x + minus u x = x := by
  unfold plus minus
  rw [← mul_add,show x+star x+(x-star x) = x+x by abel,mul_add,← add_mul,h.twice,one_mul]

theorem Half.plus_sym (h : Half L u) (x : R) : star (plus u x) = plus u x := by
  rw [plus,star_mul,h.sym,star_add,star_star,add_comm (star x),h.scalar]

theorem Half.minus_skew (h : Half L u) (x : R) : star (minus u x) = -minus u x := by
  rw [minus,star_mul,h.sym,star_sub,star_star,h.scalar,← neg_sub x,neg_mul]

theorem Half.parts (h : Half L u) (H : Dual C) (a : StarLetters L)
    (p : Word L g P) : Word L g (plus u P) ∧ Word L g (minus u P) := by
  have q := p.adjoint H a
  have l := h.word.mul (p.add q)
  have r := h.word.mul (p.sub q)
  rw [zero_add] at l r
  exact ⟨l,r⟩

/-- First-order terms have a real coefficient on the left. Their
symmetric parts have one fewer derivative. -/
inductive Cutoff (L : Letters C Y) : R → Prop where
  | low {a} : Word L tiny a → Cutoff L a
  | high {a d} : Word L tiny a → star a = a → Word L orderOne d → star d = -d →
      Word L tiny (bracket a d) → Cutoff L (a*d)
  | add {a b} : Cutoff L a → Cutoff L b → Cutoff L (a+b)

theorem Cutoff.estimates (e : Cutoff L P) (h : Half L u) (H : Dual C) (a : StarLetters L) :
    Word L tiny (plus u P) ∧ Word L skew (minus u P) := by
  have s : Word L skew P := by
    induction e with
    | low p => exact p.raise (by unfold Raises; decide)
    | high p _ d _ _ => exact p.mul d
    | add _ _ i j => exact i.add j
  refine ⟨?_, (h.parts H a s).2⟩
  clear s
  induction e with
  | low p => exact (h.parts H a p).1
  | high _ hp _ hd b =>
    rw [plus,star_mul,hp,hd,neg_mul,← sub_eq_add_neg]
    exact h.word.mul b
  | @add x y _ _ i j =>
    rw [show plus u (x+y) = plus u x + plus u y by
      unfold plus; rw [star_add]; noncomm_ring]
    exact i.add j

theorem Differential.cutoff (T : Differential C Y) (p : T.coeff 0 1 P)
    (hp : star P = P) (d : T.deriv 0 Q) (hd : star Q = -Q) :
    Cutoff T.letters (P*Q) := by
  refine .high (T.coeffWord p) hp (T.derivWord d) hd ?_
  rw [show bracket P Q = -bracket Q P by unfold bracket; rw [neg_sub]]
  exact (T.coeffWord (T.dc d p)).neg

end
end OnePatch.Angular.Calculus
