import WordChange
import WordError

namespace OnePatch.Angular.Calculus
open Filter
noncomputable section

variable {Ω R D : Type*} [Ring R] [AddCommGroup D]
variable {C : Scale Ω R D} {Y : R} {L : Letters C Y}
    {g h : Grade} {P Q : R}

abbrev orderOne : Grade := (0,1,0,0)
abbrev quotient : Grade := (1,-1,0,0)

/-- b and t denote the two *inverses*, m = M and u = M-8. -/
structure Rational (R : Type*) where
  m : R
  u : R
  b : R
  t : R

def Rational.l₁ (r : Rational R) := r.m*r.b
def Rational.l₂ (r : Rational R) := -(r.m*r.b*r.b + r.u*r.t*r.b)
def Rational.l₃ (r : Rational R) :=
  let c := r.m*r.b*r.b*r.b + r.u*r.t*r.b*r.b + r.u*r.t*r.t*r.b
  c+c

def Rational.first (r : Rational R) (i : R) := r.l₁*i
def Rational.second (r : Rational R) (i j ij : R) :=
  (r.l₁*r.l₁+r.l₂)*i*j + r.l₁*ij
def Rational.third (r : Rational R) (i j k ij ik jk : R) :=
  let a := r.l₁*r.l₂
  (r.l₁*r.l₁*r.l₁+(a+a+a)+r.l₃)*i*j*k +
    (r.l₁*r.l₁+r.l₂)*(ij*k+ik*j+jk*i)

structure RationalBounds (L : Letters C Y) (r : Rational R) : Prop where
  m : Word L mass r.m
  u : Word L mass r.u
  b : Word L resol r.b
  t : Word L resol r.t

namespace RationalBounds
variable {r : Rational R}

theorem log₁ (a : RationalBounds L r) : Word L (1,-2,0,0) r.l₁ :=
  a.m.mul a.b

theorem log₂ (a : RationalBounds L r) : Word L (1,-4,0,0) r.l₂ :=
  (((a.m.mul a.b).mul a.b).add ((a.u.mul a.t).mul a.b)).neg

theorem log₃ (a : RationalBounds L r) : Word L (1,-6,0,0) r.l₃ := by
  have c := ((((a.m.mul a.b).mul a.b).mul a.b).add
    (((a.u.mul a.t).mul a.b).mul a.b)).add (((a.u.mul a.t).mul a.t).mul a.b)
  exact c.add c

theorem raw₂ (a : RationalBounds L r) : Word L (1,-3,0,0) (r.l₁*r.l₁+r.l₂) :=
  ((a.log₁.mul a.log₁).raise (by unfold Raises; decide)).add
    (a.log₂.raise (by unfold Raises; decide))

theorem first (a : RationalBounds L r) (i : Word L orderOne P) :
    Word L quotient (r.first P) := a.log₁.mul i

theorem second {U : R} (a : RationalBounds L r) (i : Word L orderOne P)
    (j : Word L orderOne Q) (ij : Word L 0 U) :
    Word L quotient (r.second P Q U) :=
  ((a.raw₂.mul i).mul j).add ((a.log₁.mul ij).raise (by unfold Raises; decide))

theorem third {i j k u v w : R} (a : RationalBounds L r) (hi : Word L orderOne i)
    (hj : Word L orderOne j) (hk : Word L orderOne k) (hu : Word L 0 u)
    (hv : Word L 0 v) (hw : Word L 0 w) :
    Word L quotient (r.third i j k u v w) := by
  have p := a.log₁.mul a.log₂
  have q : Word L (1,-4,0,0)
      (r.l₁*r.l₁*r.l₁+(r.l₁*r.l₂+r.l₁*r.l₂+r.l₁*r.l₂)+r.l₃) :=
    ((((a.log₁.mul a.log₁).mul a.log₁).raise (by unfold Raises; decide)).add
      (((p.add p).add p).raise (by unfold Raises; decide))).add
      (a.log₃.raise (by unfold Raises; decide))
  have c := ((hu.mul hk).add (hv.mul hj)).add (hw.mul hi)
  exact (((q.mul hi).mul hj).mul hk).add ((a.raw₂.mul c).raise (by unfold Raises; decide))

end RationalBounds

end
end OnePatch.Angular.Calculus
