import RGaussParseval
import Mathlib.Analysis.Convolution

/-! The smooth spectral cutoff is realized as a scaled physical convolution. -/
open MeasureTheory MeasureTheory.Measure Filter Module Real Set
open scoped RealInnerProductSpace

namespace OnePatch.Packets
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open Leakage
set_option maxHeartbeats 1600000

def smoothCut (K f : E → ℂ) (x : E) := ∫ y, K y * f (x-y)

theorem smoothCut_int {K f : E → ℂ} (hk : Integrable K) (hf : Integrable f) :
    Integrable (smoothCut K f) :=
  hk.integrable_convolution (ContinuousLinearMap.lsmul ℂ ℂ) hf

theorem smoothCut_cont {K f : E → ℂ} (hk : Integrable K) (hc : Continuous f)
    {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) : Continuous (smoothCut K f) := by
  have hu : BddAbove (range fun x => ‖f x‖) := ⟨B, by rintro _ ⟨x,rfl⟩; exact hb x⟩
  exact hu.continuous_convolution_right_of_integrable (ContinuousLinearMap.lsmul ℂ ℂ) hk hc

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem phase_mul (ξ x y : E) : phase ξ (x-y) * phase ξ y = phase ξ x := by
  unfold phase
  rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, ← inner_add_right, sub_add_cancel]

theorem phase_int {f : E → ℂ} (hf : Integrable f) (ξ : E) :
    Integrable (fun x => phase ξ x * f x) := by
  have hc : Continuous (phase ξ) := by unfold phase; fun_prop
  refine hf.mono (hc.aestronglyMeasurable.mul hf.1) ?_
  filter_upwards with x
  rw [norm_mul, phase_norm, one_mul]

theorem analysis_smoothCut {K f : E → ℂ} (hk : Integrable K) (hf : Integrable f) (ξ : E) :
    analysis (smoothCut K f) ξ = analysis K ξ * analysis f ξ := by
  have he := integral_convolution (ContinuousLinearMap.lsmul ℂ ℂ)
    (phase_int hk ξ) (phase_int hf ξ)
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with x
  unfold smoothCut convolution
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  change phase ξ x * (K y * f (x-y)) = (phase ξ y * K y) * (phase ξ (x-y) * f (x-y))
  calc
    _ = (phase ξ (x-y) * phase ξ y) * (K y * f (x-y)) := by rw [phase_mul]
    _ = _ := by ring

theorem analysis_scale {s : ℝ} (hs : 0 < s) (K : E → ℂ) (ξ : E) :
    analysis (rescale s K) ξ = analysis K (s⁻¹ • ξ) := by
  have hh := (volume : Measure E).integral_comp_inv_smul_of_nonneg
    (fun y => phase ξ y * rescale s K y) hs.le
  have he : ∀ y, phase ξ (s⁻¹ • y) * rescale s K (s⁻¹ • y) =
      ((s ^ finrank ℝ E : ℝ) : ℂ) * (phase (s⁻¹ • ξ) y * K y) := by
    intro y
    rw [rescale, smul_inv_smul₀ hs.ne', phase, phase, real_inner_smul_left,
      real_inner_smul_right, mul_left_comm]
  simp only [he, integral_const_mul, Complex.real_smul] at hh
  exact mul_left_cancel₀ (by exact_mod_cast (pow_ne_zero (finrank ℝ E) hs.ne') :
    ((s ^ finrank ℝ E : ℝ) : ℂ) ≠ 0) hh.symm

/-- Unit scale multiplier. The concrete construction can be made from a
Schwartz cutoff by the preceding inversion formula. -/
structure CutKernel (K : E → ℂ) : Prop where
  cont : Continuous K
  int : Integrable K
  mom : Integrable (fun y => ‖y‖ * ‖K y‖)
  one : ∀ ξ, ‖ξ‖ ≤ 1 → analysis K ξ = 1
  zero : ∀ ξ, 2 < ‖ξ‖ → analysis K ξ = 0
  bound : ∀ ξ, ‖analysis K ξ‖ ≤ 1

namespace CutKernel
variable {s : ℝ} {K : E → ℂ} (h : CutKernel K)
include h

theorem rescale_int (hs : 0 < s) : Integrable (rescale s K) :=
  (h.int.comp_smul hs.ne').const_mul _

theorem scale_one (hs : 0 < s) (ξ : E) (hξ : ‖ξ‖ ≤ s) :
    analysis (rescale s K) ξ = 1 := by
  rw [analysis_scale hs]
  apply h.one
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), inv_mul_le_iff₀ hs, mul_one]
  exact hξ

theorem scale_zero (hs : 0 < s) (ξ : E) (hξ : 2*s < ‖ξ‖) :
    analysis (rescale s K) ξ = 0 := by
  rw [analysis_scale hs]
  apply h.zero
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), lt_inv_mul_iff₀ hs, mul_comm]
  exact hξ

end CutKernel
end
end OnePatch.Packets
