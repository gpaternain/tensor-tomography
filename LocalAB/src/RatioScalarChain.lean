import RatioScalarLog

/-! Chain rule for the first two derivative expressions. The last step
uses that the mixed second derivative of a quadratic is constant. -/
namespace OnePatch.Angular.Calculus
noncomputable section
set_option maxHeartbeats 900000

variable (N : ℕ) {κ : ℝ} {b i j : ℝ → ℝ} {z : ℝ}

theorem scalar_weight_second (hκ : 0 ≤ κ) (hp : ∀ u, 0 < b u)
    {v iv : ℝ} (hb : HasDerivAt b v z) (hi : HasDerivAt i iv z) :
    HasDerivAt (fun y => W N κ (b y) * (scalarRational N κ (b y)).first (i y))
      (W N κ (b z) * (scalarRational N κ (b z)).second (i z) v iv) z := by
  have h := (scalar_log_second N hκ (hp z)).comp z hb
  convert (scalar_weight_deriv N hκ hp hb).mul (h.mul hi) using 1
  simp only [Function.comp_apply, Rational.first, Rational.second]
  ring

theorem scalar_weight_third (hκ : 0 ≤ κ) (hp : ∀ u, 0 < b u)
    {v iv jv : ℝ} (ij : ℝ)
    (hb : HasDerivAt b v z) (hi : HasDerivAt i iv z) (hj : HasDerivAt j jv z) :
    HasDerivAt (fun y =>
      W N κ (b y) * (scalarRational N κ (b y)).second (i y) (j y) ij)
      (W N κ (b z) * (scalarRational N κ (b z)).third (i z) (j z) v ij iv jv) z := by
  have h := (scalar_log_second N hκ (hp z)).comp z hb
  have k := (scalar_log_third N hκ (hp z)).comp z hb
  have d := ((((h.mul h).add k).mul hi).mul hj).add (h.mul_const ij)
  convert (scalar_weight_deriv N hκ hp hb).mul d using 1
  simp only [Function.comp_apply, Rational.first, Rational.second, Rational.third]
  ring

end
end OnePatch.Angular.Calculus
