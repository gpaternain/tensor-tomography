import OperatorEnergy
import WeightRatios
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace OnePatch.Angular.Calculus
open Filter
noncomputable section

variable {Ω R D : Type*} [Ring R] [AddCommGroup D]
open MeasureTheory
open scoped RealInnerProductSpace
set_option maxHeartbeats 1200000

variable {X E H : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Spectrum (X E H : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  N : ℕ
  κ : ℝ
  s : ℝ
  t : X → ℝ
  η : X → E
  ξ : X → E
  curve : X → ℝ → H
  residual : X → H
  hk : 0 ≤ κ
  hs : 0 < s
  ht : ∀ x, |t x| ≤ 1/4
  hv : ∀ x, DifferentiableAt ℝ (curve x) 0

namespace Spectrum
variable (F : Spectrum X E H)

def logw (x : X) (z : ℝ) := Real.log (W F.N F.κ (B F.s (F.t x) (F.η x) (F.ξ x) z))
def m (x : X) := M F.N F.κ (B F.s (F.t x) (F.η x) (F.ξ x) 0)
def density (x : X) := F.m x * (1 + ‖F.ξ x‖ ^ 2 / (F.s ^ 2 + ‖F.η x‖ ^ 2)) * ‖F.curve x 0‖ ^ 2
def low (x : X) := if ‖F.η x‖ ≤ F.s then ‖F.curve x 0‖ ^ 2 else 0
def out (x : X) := ‖(-deriv (F.logw x) 0) • F.curve x 0 + F.residual x‖ ^ 2
def err (x : X) := (F.m x)⁻¹ * ‖F.residual x‖ ^ 2
def comm (x : X) := ⟪(-deriv (F.logw x) 0) • deriv (F.curve x) 0 -
    deriv (fun z => (-deriv (F.logw x) z) • F.curve x z) 0,F.curve x 0⟫

omit [MeasurableSpace X] in
theorem point (x : X) : 1/2 * F.density x - (8+(F.N:ℝ))/2 * F.low x ≤
    F.out x + 8 * F.err x + F.comm x := by
  have h : (F.m x / 2 * (1 + ‖F.ξ x‖ ^ 2 / (F.s ^ 2 + ‖F.η x‖ ^ 2)) -
      (if ‖F.η x‖ ≤ F.s then (8 + (F.N:ℝ)) / 2 else 0)) * ‖F.curve x 0‖ ^ 2 ≤
      F.out x + 8 / F.m x * ‖F.residual x‖ ^ 2 + F.comm x :=
    test_estimate F.N F.hk F.hs (F.ht x) (F.η x) (F.ξ x) (F.curve x) (F.hv x) (F.residual x)
  unfold density low err
  rw [← mul_assoc 8, ← div_eq_mul_inv]
  refine le_trans (le_of_eq ?_) h
  split <;> ring

theorem integrated (μ : Measure X) (hd : Integrable F.density μ)
    (hl : Integrable F.low μ) (ho : Integrable F.out μ) (he : Integrable F.err μ)
    (hc : Integrable F.comm μ) :
    (∫ x, F.density x ∂μ) / 2 - (8+(F.N:ℝ))/2 * (∫ x, F.low x ∂μ) ≤
    (∫ x, F.out x ∂μ) + 8 * (∫ x, F.err x ∂μ) + ∫ x, F.comm x ∂μ := by
  have h := integral_mono ((hd.const_mul (1/2)).sub (hl.const_mul ((8+(F.N:ℝ))/2)))
    ((ho.add (he.const_mul 8)).add hc) (fun x => F.point x)
  simp only [Pi.sub_apply,Pi.add_apply] at h
  have iu : Integrable (fun x => F.out x + 8 * F.err x) μ := ho.add (he.const_mul 8)
  rw [integral_sub (hd.const_mul _) (hl.const_mul _),
    integral_add iu hc, integral_add ho (he.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul] at h
  linarith only [h]
end Spectrum

end
end OnePatch.Angular.Calculus
