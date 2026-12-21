import RatioWords

/-! Scalar realization of the logarithmic derivatives in §3.
All factors are evaluated at the positive denominator x = B. -/

namespace OnePatch.Angular.Calculus
open Real
noncomputable section
set_option maxHeartbeats 900000

/-- In the scalar realization b = 1/B, t = 1/(B+κ) and u = M-8. -/
def scalarRational (N : ℕ) (κ x : ℝ) : Rational ℝ where
  m := M N κ x
  u := (N : ℝ) * κ / (x + κ)
  b := x⁻¹
  t := (x + κ)⁻¹

theorem scalarRational_u (N : ℕ) (κ x : ℝ) :
    (scalarRational N κ x).u = M N κ x - 8 := by
  simp [scalarRational, M]

variable (N : ℕ) {κ x : ℝ}

theorem weight_positive (hκ : 0 ≤ κ) (hx : 0 < x) : 0 < W N κ x := by
  unfold W
  positivity

private theorem dm (hκ : 0 ≤ κ) (hx : 0 < x) :
    HasDerivAt (fun y => (scalarRational N κ y).m)
      (-(scalarRational N κ x).u * (scalarRational N κ x).t) x := by
  convert M_hasDerivAt N hκ hx using 1
  simp only [scalarRational, div_eq_mul_inv, ← inv_pow]
  ring

private theorem du (hκ : 0 ≤ κ) (hx : 0 < x) :
    HasDerivAt (fun y => (scalarRational N κ y).u)
      (-(scalarRational N κ x).u * (scalarRational N κ x).t) x := by
  have e : (fun y => (scalarRational N κ y).u) =
      (fun y => (scalarRational N κ y).m - 8) := funext (scalarRational_u N κ)
  rw [e]
  exact (dm N hκ hx).sub_const _

private theorem db (κ : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => (scalarRational N κ y).b)
      (-(scalarRational N κ x).b * (scalarRational N κ x).b) x := by
  convert (hasDerivAt_id' x).inv hx.ne' using 1
  simp only [scalarRational, div_eq_mul_inv, ← inv_pow]
  ring

private theorem dt (hκ : 0 ≤ κ) (hx : 0 < x) :
    HasDerivAt (fun y => (scalarRational N κ y).t)
      (-(scalarRational N κ x).t * (scalarRational N κ x).t) x := by
  convert ((hasDerivAt_id' x).add_const κ).inv (show x+κ ≠ 0 by positivity) using 1
  simp only [scalarRational, div_eq_mul_inv, ← inv_pow]
  ring

theorem scalar_log_second (hκ : 0 ≤ κ) (hx : 0 < x) :
    HasDerivAt (fun y => (scalarRational N κ y).l₁)
      (scalarRational N κ x).l₂ x := by
  convert (dm N hκ hx).mul (db N κ hx) using 1
  unfold Rational.l₂
  ring

theorem scalar_log_third (hκ : 0 ≤ κ) (hx : 0 < x) :
    HasDerivAt (fun y => (scalarRational N κ y).l₂)
      (scalarRational N κ x).l₃ x := by
  have b := db N κ hx
  have h := ((scalar_log_second N hκ hx).mul b).add (((du N hκ hx).mul (dt N hκ hx)).mul b)
  convert h.neg using 1
  unfold Rational.l₃ Rational.l₂ Rational.l₁
  ring

variable {b : ℝ → ℝ} {i z : ℝ}

theorem scalar_weight_deriv (hκ : 0 ≤ κ) (hp : ∀ u, 0 < b u)
    (h : HasDerivAt b i z) :
    HasDerivAt (fun y => W N κ (b y)) (W N κ (b z) * (scalarRational N κ (b z)).first i) z := by
  have hd := (logW_hasDerivAt N hκ hp h.differentiableAt).exp
  simp only [exp_log (weight_positive N hκ (hp _)), h.deriv] at hd
  convert hd using 1
  simp only [Rational.first, Rational.l₁, scalarRational, div_eq_mul_inv]
  ring

end
end OnePatch.Angular.Calculus
