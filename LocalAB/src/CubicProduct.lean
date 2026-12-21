import SprayTerms

namespace OnePatch.Angular.Calculus
open Filter
noncomputable section

variable {Ω R D : Type*} [Ring R] [AddCommGroup D]
variable {C : Scale Ω R D} {Y : R} {L : Letters C Y}
    {g h : Grade} {P Q : R}

namespace ProductRule

/-- Move the weight all the way to the right. The derivatives are
unnormalized commutators and hence include their Fourier phase factors. -/
def d (W x : R) := bracket W x

theorem step (W x : R) : W*x = x*W + d W x := by
  unfold d bracket
  abel

theorem two (W x y : R) :
    W*(x*y) = x*y*W + x*d W y + y*d W x + d (d W x) y := by
  rw [← mul_assoc,step W x,add_mul,mul_assoc x,step W y,step (d W x) y]
  noncomm_ring

theorem three (W x y z : R) :
    W*(x*y*z) = x*y*z*W + x*y*d W z + x*z*d W y + y*z*d W x +
      x*d (d W y) z + y*d (d W x) z + z*d (d W x) y + d (d (d W x) y) z := by
  rw [← mul_assoc,two,add_mul,add_mul,add_mul,mul_assoc (x*y),step W z,
    mul_assoc x (d W y),step (d W y) z,mul_assoc y (d W x),step (d W x) z,
    step (d (d W x) y) z]
  noncomm_ring

variable {W V : R}

/-- q₁, q₂, q₃ are the normalized commutators of W with one,
two and three coordinate multiplications. There are no lower order commutator terms beyond this display. -/
def q₁ (W V x : R) := d W x * V
def q₂ (W V x y : R) := d (d W x) y * V
def q₃ (W V x y z : R) := d (d (d W x) y) z * V

def e₂ (W V x y : R) := x*q₁ W V y + y*q₁ W V x + q₂ W V x y
def e₃ (W V x y z : R) :=
  x*y*q₁ W V z + x*z*q₁ W V y + y*z*q₁ W V x +
  x*q₂ W V y z + y*q₂ W V x z + z*q₂ W V x y + q₃ W V x y z

theorem first (h : W*V = 1) (x : R) : W*x*V = x+q₁ W V x := by
  rw [step W x,add_mul,mul_assoc,h,mul_one]; rfl

theorem second (h : W*V = 1) (x y : R) : W*(x*y)*V = x*y+e₂ W V x y := by
  rw [two,add_mul,add_mul,add_mul,mul_assoc (x*y),h,mul_one]
  unfold e₂ q₁ q₂
  noncomm_ring

theorem third (h : W*V = 1) (x y z : R) : W*(x*y*z)*V = x*y*z+e₃ W V x y z := by
  rw [three,add_mul,add_mul,add_mul,add_mul,add_mul,add_mul,add_mul,mul_assoc (x*y*z),h,mul_one]
  unfold e₃ q₁ q₂ q₃
  noncomm_ring

theorem with_factors {a x v e : R} (l : W*a = a*W) (r : v*V = V*v)
    (h : W*x*V = x+e) : W*(a*x*v)*V = a*x*v + a*e*v := by
  rw [← mul_assoc,← mul_assoc W a,l,mul_assoc (a*W*x),r,← mul_assoc,
    mul_assoc a W x,mul_assoc a (W*x),h,mul_add,add_mul]

end ProductRule

end
end OnePatch.Angular.Calculus
