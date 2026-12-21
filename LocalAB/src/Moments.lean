import TimeTest
import TestDecay

/-! The inverse Fourier test phase uses the positive sign. One
frequency derivative therefore inserts i times the time variable. -/
namespace OnePatch.Physical.Geometry.Frequency
open Gaussian MeasureTheory Filter Complex Set
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1000000

variable {f : ℝ → ℂ}

theorem time_power (j : ℕ) (hf : Transport.Test univ f) :
    Transport.Test univ (fun t : ℝ => (t:ℂ)^j * f t) :=
  hf.mul (Complex.ofRealCLM.contDiff.pow j)

private theorem dphase (η t : ℝ) :
    HasDerivAt (fun y : ℝ => phase t y) ((I*t)*phase t η) η := by
  have h := (((hasDerivAt_id' (η:ℂ)).const_mul (I*t)).cexp).comp_ofReal
  simpa only [phase,mul_one,one_mul,mul_comm (I * (t:ℂ))] using h

theorem deriv_test (hf : Transport.Test univ f) (η : ℝ) :
    HasDerivAt (test f) (I * test (fun t => t * f t) η) η := by
  let F := fun y t : ℝ => phase t y * f t
  let G := fun y t : ℝ => I * (phase t y * (t * f t))
  have hc := hf.1.continuous
  have hF (y) : Continuous (F y) := by unfold F phase; fun_prop
  have hG (y) : Continuous (G y) := by unfold G phase; fun_prop
  have h₀ : Integrable (F η) :=
    (hF η).integrable_of_hasCompactSupport hf.compact.mul_left
  have h₁ : Integrable (fun t : ℝ => ‖(t:ℂ) * f t‖) :=
    ((Complex.continuous_ofReal.mul hc).integrable_of_hasCompactSupport hf.compact.mul_left).norm
  have hd (t y : ℝ) : HasDerivAt (F · t) (G y t) y := by
    unfold G F
    convert (dphase y t).mul_const (f t) using 1
    ring
  have hb (t y : ℝ) : ‖G y t‖ ≤ ‖(t:ℂ) * f t‖ := by
    have h : ‖phase t y‖ = 1 := by
      rw [phase,norm_exp]
      simp [Complex.mul_re,Complex.mul_im]
    rw [show G y t = I * (phase t y * ((t:ℂ)*f t)) from rfl,
      norm_mul,norm_I,one_mul,norm_mul,h,one_mul]
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (x₀ := η) zero_lt_one
    (Eventually.of_forall fun y => (hF y).aestronglyMeasurable) h₀
    (hG η).aestronglyMeasurable (Eventually.of_forall fun t y _ => hb t y)
    h₁ (Eventually.of_forall fun t y _ => hd t y)
  rw [test,← integral_const_mul]
  exact he.2

theorem moment (j : ℕ) (hf : Transport.Test univ f) (η : ℝ) :
    (deriv^[j] (Gaussian.test f)) η =
      Complex.I^j * Gaussian.test (fun t : ℝ => (t:ℂ)^j * f t) η := by
  induction j generalizing η with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',funext ih,
      ((deriv_test (time_power j hf) η).const_mul (I^j)).deriv]
    simp only [pow_succ',mul_assoc]
    ring

theorem moment_diff (j : ℕ) (hf : Transport.Test univ f) :
    Differentiable ℝ (deriv^[j] (Gaussian.test f)) := by
  rw [funext (moment j hf)]
  exact fun η => ((deriv_test (time_power j hf) η).const_mul (I^j)).differentiableAt

end
end OnePatch.Physical.Geometry.Frequency
