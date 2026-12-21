import RGaussIntegrated
import WeightRatios

/-! The unattenuated low-frequency bound from the exact slope multiplier. -/
open MeasureTheory MeasureTheory.Measure Filter Module Real Set
open scoped RealInnerProductSpace

namespace OnePatch.Packets
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open OnePatch.Angular Leakage
set_option maxHeartbeats 1400000

def bareConstant (A : ℝ) := (25:ℝ) ^ 8 * (2*A) ^ 16 * (Nat.factorial 16 : ℝ)

def weightedProfile (A t : ℝ) (n : ℕ) (u : E → ℂ) (η : E) :=
  (W n (((16:ℝ)^2 - 1)*(A*n)^2) (slopeB (A*n) t η) : ℂ) * u η

theorem bare_low {A t : ℝ} {n : ℕ} (hn : 1 ≤ n) (hA : 0 < A) (ht : |t| ≤ 1/4)
    {f u : E → ℂ} (hi : Integrable f) (he : analysis f = weightedProfile A t n u)
    (hu : Integrable (fun η => ‖u η‖^2)) :
    lowMass (4*(A*n)) f ≤ (bareConstant A)^2 * (1/16)^n * ∫ η, ‖u η‖^2 := by
  rw [← integral_const_mul]
  refine integral_mono (low_int hi _) (hu.const_mul _) (fun η => ?_)
  dsimp only [low]
  split
  · rename_i hp
    obtain ⟨hl,hr⟩ := low_frequency (D := 16) le_rfl hA hn ht η hp
    rw [he, weightedProfile, slopeB, norm_mul, Complex.norm_of_nonneg hl, mul_pow]
    refine mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hl hr 2).trans_eq ?_) (sq_nonneg _)
    unfold bareConstant
    rw [mul_pow, ← pow_mul (1/4:ℝ), pow_mul' (1/4:ℝ) n 2]
    norm_num
  · rw [norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity

end
end OnePatch.Packets
