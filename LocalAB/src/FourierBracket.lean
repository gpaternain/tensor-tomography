import SlopeCoordinate
import RatioScalarMixed

namespace OnePatch.Angular.Calculus
open Filter
noncomputable section

variable {Ω R D : Type*} [Ring R] [AddCommGroup D]
open MeasureTheory ProductRule
open scoped FourierTransform
set_option maxHeartbeats 1800000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- At fixed t and x. Use 2πi q as the physical coordinate operator. -/
structure SlopeTest (R D E : Type*) [Ring R] [AddCommGroup D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] where
  act : R →+* AddMonoid.End D
  u : D →+ (E → ℂ)
  q : E → R
  integrable : ∀ v, Integrable (u v)
  moment : ∀ v, Integrable (fun y => ‖y‖ * ‖u v y‖)
  coord : ∀ v i, u (act (q i) v) = coordinate (u v) i

namespace SlopeTest

variable (T : SlopeTest R D E) {A B : R} {a b : E → ℝ}

def Symbol (A : R) (a : E → ℝ) : Prop :=
  ∀ v x, 𝓕 (T.u (T.act A v)) x = a x • 𝓕 (T.u v) x

theorem prod (ha : T.Symbol A a) (hb : T.Symbol B b) : T.Symbol (A*B) (fun x => a x*b x) := by
  intro v x
  rw [map_mul]
  change 𝓕 (T.u (T.act A (T.act B v))) x = _
  rw [ha,hb,mul_smul]

theorem diff (i : E) (ha : T.Symbol A a) (h : ∀ x, LineDifferentiableAt ℝ a x i) :
    T.Symbol (d A (T.q i)) (fun x => lineDeriv ℝ a x i) := by
  intro v x
  have f (w : D) : HasLineDerivAt ℝ (𝓕 (T.u w)) (-(𝓕 (T.u (T.act (T.q i) w)) x)) x i := by
    rw [T.coord]
    exact fourier_coordinate (T.integrable _) (T.moment _) x i
  have b := f (T.act A v)
  rw [show 𝓕 (T.u (T.act A v)) = fun y => a y • 𝓕 (T.u v) y from funext (ha v)] at b
  have c := (h x).hasLineDerivAt
  unfold HasLineDerivAt at b c
  have f' := f v
  unfold HasLineDerivAt at f'
  have l := (c.smul f').unique b
  simp only [zero_smul,add_zero,smul_neg] at l
  unfold d bracket
  rw [map_sub,map_mul,map_mul]
  change 𝓕 (T.u (T.act A (T.act (T.q i) v) - T.act (T.q i) (T.act A v))) x = _
  rw [map_sub,fourier_sub (T.integrable _) (T.integrable _),Pi.sub_apply,ha]
  rw [add_comm] at l
  exact (show ∀ a b c : ℂ, a + -b = -c → b-c = a from by
    intro a b c e; rw [← sub_eq_add_neg] at e; rw [sub_eq_iff_eq_add.mp e]; abel) _ _ _ l
end SlopeTest

end
end OnePatch.Angular.Calculus
