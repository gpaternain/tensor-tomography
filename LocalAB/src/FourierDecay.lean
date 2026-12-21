import FourierDerivatives
import FourierProduct
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! The finite-order derivative test for compactly supported coefficients
in §3. The order depends only on the two weights and the slope dimension. -/
namespace OnePatch.Angular
open Real MeasureTheory
open scoped FourierTransform ContDiff
noncomputable section
set_option maxHeartbeats 1200000
attribute [local instance 101] secondCountableTopologyEither_of_left

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem slope_fourier_decay (m : ℕ) {a : E → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) (y : E) :
    ‖y‖ ^ m * ‖𝓕 a y‖ ≤ 2 ^ m * slopeCost m a := by
  have h := Real.pow_mul_norm_iteratedFDeriv_fourierIntegral_le
    (K := ⊤) (N := ⊤) (k := 0) (n := m) ha
    (fun k n _ _ => slope_derivative_integrable ha hc k n) le_top le_top y
  simpa [Finset.sum_product, slopeCost] using h

theorem slope_fourier_bounds (m : ℕ) {a : E → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) {D : ℝ} (hd : slopeCost m a ≤ D) :
    (∀ y, ‖𝓕 a y‖ ≤ 2 ^ m * D) ∧
    (∀ y, ‖y‖ ^ m * ‖𝓕 a y‖ ≤ 2 ^ m * D) := by
  constructor
  · intro y
    have h : ‖𝓕 a y‖ ≤ ∫ q, ‖a q‖ :=
      VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
    exact ((h.trans (slopeCost_zero_le m a)).trans hd).trans
      (le_mul_of_one_le_left ((slopeCost_nonneg m a).trans hd) (one_le_pow₀ one_le_two))
  · intro y
    exact (slope_fourier_decay m ha hc y).trans (mul_le_mul_of_nonneg_left hd (by positivity))

theorem slope_fourier_moments (b j : ℝ) {a : E → ℂ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) {D : ℝ} (hd : slopeCost (momentOrder E b j) a ≤ D) :
    Integrable (momentKernel b j (𝓕 a)) ∧
    (∫ y, momentKernel b j (𝓕 a) y) ≤
      2 ^ momentOrder E b j * (2 ^ momentOrder E b j * D) * ∫ y, slopeTail E y := by
  obtain ⟨h₀,h₁⟩ := slope_fourier_bounds _ ha hc hd
  exact kernel_moment b j
    (fourier_continuous (ha.continuous.integrable_of_hasCompactSupport hc)) h₀ h₁

end
end OnePatch.Angular
