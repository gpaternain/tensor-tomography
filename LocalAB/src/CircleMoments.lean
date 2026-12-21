import Laurent
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Frequency derivatives of the contour transform. We use the exponential
of the bounded multiplication operator on the whole circle, so no
differentiability assumption on the boundary data is needed here. -/
namespace OnePatch.Physical.Geometry.Contour
open OnePatch.Laurent.Circle
open scoped BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1600000

variable {T : ℝ}

theorem first_moment (hT : 0 < T) (U : ℝ →ᵇ ℂ) (η : ℝ) :
    HasDerivAt (integral T U) (-Complex.I * integral T (multiply hT U) η) η := by
  let C := circle (W := ℂ) hT
  let F := C.R.comp ((ContinuousLinearMap.apply ℂ (ℝ →ᵇ ℂ)) U)
  have h := F.hasFDerivAt.comp_hasDerivAt (η : ℂ)
    (hasDerivAt_exp_smul_const ((-Complex.I) • C.T) (η : ℂ))
  have h' := h.comp_ofReal
  simp only [Function.comp_apply, F, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_smul, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul] at h'
  rw [show integral T U = C.transform U from funext fun y =>
    (transform_eq_integral hT U y).symm, ← transform_eq_integral hT]
  exact h'

theorem moment (hT : 0 < T) (j : ℕ) (U : ℝ →ᵇ ℂ) (η : ℝ) :
    Complex.I ^ j * iteratedDeriv j (integral T U) η = integral T ((multiply hT)^[j] U) η := by
  have aux (k : ℕ) (y : ℝ) : iteratedDeriv k (integral T U) y =
      (-Complex.I)^k * integral T ((multiply hT)^[k] U) y := by
    induction k generalizing y with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, funext ih, Function.iterate_succ_apply',
        ((first_moment hT ((multiply hT)^[k] U) y).const_mul ((-Complex.I)^k)).deriv,
        pow_succ, mul_assoc]
  rw [aux, ← mul_assoc, ← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow, one_mul]

end
end OnePatch.Physical.Geometry.Contour
