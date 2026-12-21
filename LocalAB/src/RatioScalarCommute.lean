import RatioScalarMixed
import CubicProduct
import Mathlib.Analysis.Complex.RealDeriv

/-! Fourier interpretation of the commutator with a coordinate. The
normalizing factor c in coordinate multiplication is left explicit. -/
namespace OnePatch.Angular.Calculus
noncomputable section
set_option maxHeartbeats 1300000

namespace SymbolAction

variable {E D R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup D] [Ring R] (act : R →+* AddMonoid.End D)
    (π : D →+ (E → ℂ)) (c : ℂ) (X : E → R)

def Represents (P : R) (a : ℂ) (w : E → ℝ) : Prop :=
  ∀ v y, π (act P v) y = a * (w y : ℂ) * π v y

structure Coordinates : Prop where
  reg : ∀ v y i, LineDifferentiableAt ℝ (π v) y i
  coord : ∀ v y i, π (act (X i) v) y = c * lineDeriv ℝ (π v) y i

variable {act π c X}

theorem commute (h : Coordinates act π c X) {P : R} {a : ℂ} {w : E → ℝ}
    (hp : Represents act π P a w) (i : E)
    (hw : ∀ y, LineDifferentiableAt ℝ w y i) :
    Represents act π (ProductRule.d P (X i)) (-c * a) (fun y => lineDeriv ℝ w y i) := by
  intro v y
  have hd : HasDerivAt (fun z : ℝ => w (y + z • i)) (lineDeriv ℝ w y i) 0 :=
    (hw y).hasLineDerivAt
  have hv : HasDerivAt (fun z : ℝ => π v (y + z • i)) (lineDeriv ℝ (π v) y i) 0 :=
    (h.reg v y i).hasLineDerivAt
  have hu : lineDeriv ℝ (π (act P v)) y i =
      a * Complex.ofReal (lineDeriv ℝ w y i) * π v y + a * (w y : ℂ) * lineDeriv ℝ (π v) y i := by
    have he : π (act P v) = fun z => a * (w z : ℂ) * π v z := funext (hp v)
    rw [he]
    simpa only [lineDeriv, zero_smul, add_zero] using ((hd.ofReal_comp.const_mul a).mul hv).deriv
  unfold ProductRule.d bracket
  rw [map_sub, map_mul, map_mul]
  change π (act P (act (X i) v) - act (X i) (act P v)) y = _
  rw [map_sub, Pi.sub_apply, hp, h.coord, h.coord, hu]
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem normalize {P V : R} {a : ℂ} {w W : E → ℝ}
    (hp : Represents act π P a w) (hv : Represents act π V 1 (fun y => (W y)⁻¹)) :
    Represents act π (P * V) a (fun y => w y / W y) := by
  intro v y
  rw [map_mul]
  change π (act P (act V v)) y = _
  rw [hp, hv, Complex.ofReal_div, Complex.ofReal_inv, div_eq_mul_inv]
  ring

end SymbolAction
end
end OnePatch.Angular.Calculus
