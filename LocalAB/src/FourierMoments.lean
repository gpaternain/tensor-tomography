import WeightedConvolution
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Integrable majorant for the §3 multiplier kernels. The decay order is
explicit. Uniform bounds at orders zero and `momentOrder` suffice. -/

namespace OnePatch.Angular
open Real MeasureTheory Module Filter
noncomputable section

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (b j : ℝ)

def momentOrder : ℕ := ⌈2 * |b| + |j| + (finrank ℝ E + 1)⌉₊

def slopeTail (y : E) : ℝ := (1 + ‖y‖) ^ (- ((finrank ℝ E : ℝ) + 1))

variable {E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem momentKernel_nonneg (K : E → ℂ) (y : E) : 0 ≤ momentKernel b j K y := by
  unfold momentKernel
  positivity

private lemma one_add_pow_bound {x a D : ℝ} {k : ℕ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (ha₀ : a ≤ D) (ha₁ : x ^ k * a ≤ D) :
    (1 + x) ^ k * a ≤ 2 ^ k * D := by
  rcases le_total x 1 with h|h
  · have h1 : 1 + x ≤ 2 := by linarith
    gcongr
  · have h1 : 1 + x ≤ 2 * x := by linarith
    calc
      _ ≤ (2 * x) ^ k * a := by gcongr
      _ = 2 ^ k * (x ^ k * a) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left ha₁ (by positivity)

omit [FiniteDimensional ℝ E] in
theorem kernel_bound {K : E → ℂ} {D : ℝ} (h₀ : ∀ y, ‖K y‖ ≤ D)
    (h₁ : ∀ y, ‖y‖ ^ momentOrder E b j * ‖K y‖ ≤ D) (y : E) :
    momentKernel b j K y ≤ 2 ^ momentOrder E b j * D * slopeTail E y := by
  have hp : 0 < 1 + ‖y‖ := by positivity
  unfold momentKernel slopeTail
  rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, le_div_iff₀ (rpow_pos_of_pos hp _),
    mul_right_comm, ← rpow_add hp]
  apply le_trans _ (one_add_pow_bound (norm_nonneg _) (norm_nonneg _) (h₀ y) (h₁ y))
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (by simp) (Nat.le_ceil _)

variable [MeasurableSpace E] [BorelSpace E]

theorem kernel_moment {K : E → ℂ} {D : ℝ} (hc : Continuous K)
    (h₀ : ∀ y, ‖K y‖ ≤ D)
    (h₁ : ∀ y, ‖y‖ ^ momentOrder E b j * ‖K y‖ ≤ D) :
    Integrable (momentKernel b j K) ∧
    (∫ y, momentKernel b j K y) ≤ 2 ^ momentOrder E b j * D * ∫ y, slopeTail E y := by
  have hi : Integrable (slopeTail E) := integrable_one_add_norm (by linarith)
  have hi' := hi.const_mul (2 ^ momentOrder E b j * D)
  have hc' : Continuous (momentKernel b j K) :=
    ((continuous_const.add continuous_norm).rpow_const
      (fun y => Or.inr (by positivity))).mul hc.norm
  have hk : Integrable (momentKernel b j K) := by
    apply hi'.mono' hc'.aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_of_nonneg (momentKernel_nonneg b j K y)]
    exact kernel_bound b j h₀ h₁ y
  refine ⟨hk, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hk hi' (kernel_bound b j h₀ h₁)

end
end OnePatch.Angular
