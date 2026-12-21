import MLSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ContDiff.Bounds

namespace OnePatch.Midpoint
open Filter Set Metric Complex MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5800
variable {Z F : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The derivative of an exponential of a linear functional is a fixed
multiple of the original function. -/
theorem exp_jet_le (L : Y →L[ℝ] ℂ) (n : ℕ) (y : Y) :
    ‖iteratedFDeriv ℝ n (fun u => exp (L u)) y‖ ≤ ‖L‖^n * ‖exp (L y)‖ := by
  induction n with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ n ih =>
    let B := ((ContinuousLinearMap.lsmul ℝ (E := Y →L[ℝ] ℂ) ℂ).flip L)
    have hb : ‖B‖ ≤ ‖L‖ := by
      apply B.opNorm_le_bound (norm_nonneg _)
      intro c
      change ‖c • L‖ ≤ _
      exact (norm_smul_le c L).trans_eq (mul_comm _ _)
    have hd : fderiv ℝ (fun u => exp (L u)) = B ∘ (fun u => exp (L u)) := by
      funext u
      exact L.hasFDerivAt.cexp.fderiv
    rw [← norm_iteratedFDeriv_fderiv,hd,B.iteratedFDeriv_comp_left
      (show ContDiffAt ℝ ∞ (fun u => exp (L u)) y from L.contDiff.cexp.contDiffAt) (mod_cast le_top)]
    refine (B.norm_compContinuousMultilinearMap_le _).trans ?_
    rw [pow_succ',mul_assoc]
    exact mul_le_mul hb ih (norm_nonneg _) (norm_nonneg _)

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def oscillation (ξ : X) (x : X) : ℂ := exp (2 * ↑Real.pi * I * (⟪ξ,x⟫ : ℂ))

def phaseLinear (ξ : X) : X →L[ℝ] ℂ :=
  (2 * ↑Real.pi * I : ℂ) • (Complex.ofRealCLM.comp (innerSL ℝ ξ))

theorem phaseLinear_le (ξ : X) : ‖phaseLinear ξ‖ ≤ (2 * Real.pi) * ‖ξ‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖(2 * ↑Real.pi * I : ℂ) * (⟪ξ,x⟫ : ℂ)‖ ≤ _
  rw [norm_mul,Complex.norm_real,mul_assoc (2 * Real.pi) ‖ξ‖ ‖x‖]
  have hk : ‖(2 * ↑Real.pi * I : ℂ)‖ = (2 * Real.pi) := by
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,
      Real.norm_of_nonneg Real.pi_pos.le,Complex.norm_ofNat]
  rw [hk]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) Real.two_pi_pos.le

theorem oscillation_smooth (ξ : X) : ContDiff ℝ ∞ (oscillation ξ) :=
  (phaseLinear ξ).contDiff.cexp

theorem oscillation_bound (ξ x : X) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (oscillation ξ) x‖ ≤ (2 * Real.pi)^n * (1 + ‖ξ‖)^n := by
  have hnorm : ‖exp (phaseLinear ξ x)‖ = 1 := by
    change ‖exp (2 * ↑Real.pi * I * (⟪ξ,x⟫ : ℂ))‖ = 1
    rw [Complex.norm_exp]
    simp [mul_re,mul_im]
  refine (exp_jet_le (phaseLinear ξ) n x).trans ?_
  rw [hnorm,mul_one,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((phaseLinear_le ξ).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left one_pos.le) (by positivity))) n


end
end OnePatch.Midpoint

