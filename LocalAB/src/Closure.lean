import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! Use the real inner product, D for D_Y w and P,R for norms squared divided by 2hA. -/
namespace OnePatch.Closure
open scoped RealInnerProductSpace
noncomputable section

def ray (y t : ℝ) : ℝ := (1-y*t)^2 / (1-t)^4

theorem ray_deriv (y t : ℝ) (ht : 1-t ≠ 0) :
    HasDerivAt (ray y) ((4 * (1-y*t)^2 - 2*y*(1-y*t)*(1-t))/(1-t)^5) t := by
  have d := hasDerivAt_id' t
  have a := (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_const t y).mul d)
  have b := (hasDerivAt_const t (1:ℝ)).sub d
  convert (a.pow 2).div (b.pow 4) (pow_ne_zero 4 ht) using 1
  field_simp
  ring

/-- The model bracket is the negative second derivative. -/
theorem bracket (y : ℝ) :
    HasDerivAt (deriv (ray y)) (20-16*y+2*y^2) 0 := by
  have d := hasDerivAt_id' (0:ℝ)
  have a := (hasDerivAt_const 0 (1:ℝ)).sub ((hasDerivAt_const 0 y).mul d)
  have b := (hasDerivAt_const 0 (1:ℝ)).sub d
  have c := ((hasDerivAt_const 0 (4:ℝ)).mul (a.pow 2)).sub
    (((hasDerivAt_const 0 (2*y)).mul a).mul b)
  have h : HasDerivAt (fun t : ℝ =>
      (4 * (1-y*t)^2 - 2*y*(1-y*t)*(1-t))/(1-t)^5) (20-16*y+2*y^2) 0 := by
    convert c.div (b.pow 5) (by norm_num) using 1
    norm_num
    ring
  apply h.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
  exact (ray_deriv y t (sub_ne_zero.mpr (ne_of_gt ht))).deriv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Q (w D : H) : ℝ := -20*‖w‖^2 + 16*⟪D,w⟫ - 2*‖D‖^2

theorem completion (w D : H) :
    Q w D + 17/2 * ‖D - (2:ℝ) • w‖^2 =
      (‖w‖^2 + ‖D‖^2)/2 + 3/2 * ‖(2:ℝ) • D - (3:ℝ) • w‖^2 := by
  unfold Q
  simp only [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos (show (0:ℝ) < 2 by norm_num),
    abs_of_pos (show (0:ℝ) < 3 by norm_num)]
  ring

/-- u and v represent -i Pw and -i P* w, so u-v = 2Vw. -/
theorem from_imaginary (w D u v : H) (z e A : ℝ) (ha : 0 < A) (he : 0 ≤ e)
    (hv : ‖(u-v) - (4*A) • (D - (2:ℝ) • w)‖ ≤ 2*A*(2*z+e)) :
    ‖D - (2:ℝ) • w‖ ≤ z + e + (‖u‖ + ‖v‖)/(4*A) := by
  have h := norm_sub_norm_le ((4*A) • (D - (2:ℝ) • w)) (u-v)
  rw [norm_sub_rev ((4*A) • (D - (2:ℝ) • w)) (u-v), norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 4*A)] at h
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 4*A)]
  nlinarith [norm_sub_le u v]

theorem mismatch {u v z e A h d : ℝ} (hh : 0 < h) (ha : 0 < A)
    (hsmall : 100*h ≤ A) (hd : 0 ≤ d)
    (hi : d ≤ z + e + (u+v)/(4*A)) :
    17/2*d^2 ≤ 17*z^2 + 34*e^2 + (u^2/(2*h*A)+v^2/(2*h*A))/10 := by
  let t := (u+v)/(4*A)
  have h₁ : 17/2*d^2 ≤ 17*z^2 + 34*e^2 + 34*t^2 := by
    have h₂ : d^2 ≤ (z+e+t)^2 := pow_le_pow_left₀ hd hi 2
    nlinarith only [h₂, sq_nonneg (z-(e+t)), sq_nonneg (e-t)]
  have h₂ : 34*t^2 ≤ (u^2/(2*h*A)+v^2/(2*h*A))/10 := by
    dsimp [t]
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg ha.le (mul_nonneg (show 0 ≤ A - 85*h by linarith)
      (add_nonneg (sq_nonneg u) (sq_nonneg v))),
      mul_nonneg ha.le (mul_nonneg hh.le (sq_nonneg (u-v)))]
  linarith

theorem gap {a b z d e P R q : ℝ}
    (hn : a + b + z = 1)
    (he : 0 ≤ e) (he' : e ≤ 1/100)
    (hs : (a^2+b^2)/2 ≤ q + 17/2*d^2)
    (hm : 17/2*d^2 ≤ 17*z^2 + 34*e^2 + (P+R)/10)
    (hc : R + q - e ≤ P)
    (hg : 25*z^2 - e ≤ R) :
    1/10 ≤ P := by
  have hnorm : (1:ℝ)/3 ≤ a^2+b^2+z^2 := by
    have h := congrArg (fun x : ℝ => x^2) hn
    change (a+b+z)^2 = (1:ℝ)^2 at h
    nlinarith only [h, sq_nonneg (a-b), sq_nonneg (a-z), sq_nonneg (b-z)]
  nlinarith only [hnorm, hs, hm, hc, hg, he', sq_nonneg z, mul_le_mul_of_nonneg_left he' he]


/-- A contrary family would have ‖u‖²/(2hA) → 0. No such small input
exists even for one cell meeting these finite thresholds. -/
theorem coercive (w D u v : H) (z e h A : ℝ) (hh : 0 < h) (ha : 0 < A)
    (hsmall : 100*h ≤ A) (he : 0 ≤ e) (he' : e ≤ 1/100)
    (hn : ‖w‖ + ‖D‖ + z = 1)
    (hc : ‖v‖^2/(2*h*A) + Q w D - e ≤ ‖u‖^2/(2*h*A))
    (hg : 25*z^2 - e ≤ ‖v‖^2/(2*h*A))
    (hv : ‖(u-v) - (4*A) • (D - (2:ℝ) • w)‖ ≤ 2*A*(2*z+e)) :
    1/10 ≤ ‖u‖^2/(2*h*A) := by
  have hi := from_imaginary w D u v z e A ha he hv
  have hm := mismatch hh ha hsmall (norm_nonneg _) hi
  apply gap hn he he' _ hm hc hg
  rw [completion]
  linarith only [sq_nonneg ‖(2:ℝ) • D - (3:ℝ) • w‖]

end
end OnePatch.Closure
#print axioms OnePatch.Closure.bracket
#print axioms OnePatch.Closure.coercive
