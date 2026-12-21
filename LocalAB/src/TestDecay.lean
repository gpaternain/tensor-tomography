import CellEventual
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The time tests in the Gaussian support criterion. Each integration
by parts gains one frequency factor. Taking k+2 such factors leaves a
square-integrable majorant after division by the dyadic weight. -/
namespace OnePatch.Physical.Geometry
open Gaussian MeasureTheory Filter
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1000000

variable {ψ : ℝ → ℂ}

private theorem phase_derivative (η t : ℝ) :
    HasDerivAt (fun u : ℝ => phase u η) ((Complex.I*η)*phase t η) t := by
  have h := ((((hasDerivAt_id' (t:ℂ)).const_mul Complex.I).mul_const (η:ℂ)).cexp).comp_ofReal
  simpa only [phase,mul_one,mul_comm (Complex.I * (η:ℂ))] using h

theorem test_derivative (hc : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (η : ℝ) :
    test (deriv ψ) η = -((Complex.I*η) * test ψ η) := by
  obtain ⟨hd,he⟩ := contDiff_infty_iff_deriv.mp hc
  have hp : Continuous (fun t => phase t η) := by unfold phase; fun_prop
  have hq : Continuous (fun t => (Complex.I*η) * phase t η) := continuous_const.mul hp
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun t => phase t η) (u' := fun t => (Complex.I*η)*phase t η)
    (v := ψ) (v' := deriv ψ) (phase_derivative η) (fun t => (hd t).hasDerivAt)
    ((hp.mul he.continuous).integrable_of_hasCompactSupport hs.deriv.mul_left)
    ((hq.mul hc.continuous).integrable_of_hasCompactSupport hs.mul_left)
    ((hp.mul hc.continuous).integrable_of_hasCompactSupport hs.mul_left)
  simp only [test,mul_assoc,integral_const_mul] at h ⊢
  exact h

theorem test_polynomial (n : ℕ) (hc : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, (1+|η|)^n * ‖test ψ η‖ ≤ C := by
  induction n generalizing ψ with
  | zero =>
    refine ⟨∫ t, ‖ψ t‖,integral_nonneg (fun t => norm_nonneg _),?_⟩
    intro η
    rw [pow_zero,one_mul,test]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    refine Eventually.of_forall fun t => ?_
    change ‖phase t η * ψ t‖ = ‖ψ t‖
    rw [norm_mul,phase,Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
  | succ n ih =>
    obtain ⟨C,hC,H⟩ := ih hc hs
    obtain ⟨D,hD,G⟩ := ih (contDiff_infty_iff_deriv.mp hc).2 hs.deriv
    refine ⟨C+D,add_nonneg hC hD,?_⟩
    intro η
    have g := G η
    rw [test_derivative hc hs,norm_neg,norm_mul,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs] at g
    rw [pow_succ]
    linarith only [H η,g]

theorem test_decay (k : ℕ) (hc : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    Integrable (fun η => (‖Gaussian.test ψ η‖ / Dyadic.weight k η)^2) := by
  obtain ⟨C,hC,h⟩ := test_polynomial (k+2) hc hs
  have hm : StronglyMeasurable (test ψ) := by
    have ht := hc.continuous
    have h' : Continuous (fun p : ℝ × ℝ => phase p.2 p.1 * ψ p.2) := by
      unfold phase
      fun_prop
    exact h'.stronglyMeasurable.integral_prod_right'
  have hw : Continuous (Dyadic.weight k) :=
    ((continuous_const.add continuous_id.abs).pow (k+1)).inv₀ (fun _ => by positivity)
  refine (integrable_inv_one_add_sq.const_mul (C^2)).mono' ?_ ?_
  · exact ((hm.measurable.norm.div hw.measurable).pow_const 2).aestronglyMeasurable
  · refine Eventually.of_forall fun η => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _),Dyadic.weight,div_inv_eq_mul,
      ← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    have h₁ : 1+η^2 ≤ (1+|η|)^2 := by
      rw [add_sq,sq_abs]
      linarith only [abs_nonneg η]
    have h₂ := h η
    rw [pow_succ _ (k+1)] at h₂
    exact (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans (by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      exact le_trans (le_of_eq (by ring)) h₂)

end
end OnePatch.Physical.Geometry
