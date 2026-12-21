import FourierInversion
import FourierSum
import FourierWeighted

/-! Uniform weighted estimate for a constant plus an integrable coefficient
with quantitative Fourier decay. See FourierMultiplier for uniform estimates
in terms of finitely many physical derivatives. -/

namespace OnePatch.Angular
open Real MeasureTheory
open scoped FourierTransform
noncomputable section
set_option maxHeartbeats 1200000
attribute [local instance 101] secondCountableTopologyEither_of_left

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

theorem weighted_multiplier_decay (N : ℕ) (b j : ℝ) {s t κ A D : ℝ}
    (hs : 1 ≤ s) (ht : |t| ≤ 1/4) (hk : 0 ≤ κ)
    {c : ℂ} (hc : ‖c‖ ≤ A) {a : E → ℂ} (ha : Continuous a) (hp : HasCompactSupport a)
    (h₀ : ∀ y, ‖𝓕 a y‖ ≤ D) (h₁ : ∀ y, ‖y‖ ^ momentOrder E b j * ‖𝓕 a y‖ ≤ D)
    {u : E → H} (hu : Integrable u)
    (h₂ : Integrable (fun z => ‖slopeWeight N κ s t b j z • 𝓕 u z‖ ^ 2)) :
    let w : E → ℝ := slopeWeight N κ s t b j
    let g := 𝓕 (fun q => (c + a q) • u q)
    Integrable (fun x => ‖w x • g x‖ ^ 2) ∧
    (∫ x, ‖w x • g x‖ ^ 2) ≤
      2 * (A ^ 2 + multiplierBound E b j D ^ 2) * ∫ x, ‖w x • 𝓕 u x‖ ^ 2 := by
  have hi : Integrable a := ha.integrable_of_hasCompactSupport hp
  have hF := fourier_continuous hi
  have hK := kernel_integrable b j hF (kernel_moment b j hF h₀ h₁).1
  have hw : Continuous (slopeWeight N κ s t b j : E → ℝ) := slopeWeight_continuous N b j hs hk
  have hG := fourier_continuous (physical_product_integrable ha hp hu)
  have h := weighted_multiplier_inv N b j hs ht hk hF hK h₀ h₁ hu h₂
  rw [ha.fourier_inversion hi hK] at h
  have hm := multiplier_sum c (hw.smul (fourier_continuous hu)).stronglyMeasurable
    (hw.smul hG).stronglyMeasurable h₂ h.1 hc h.2
  dsimp only
  simp_rw [physical_constant_product c ha hp hu, smul_add, smul_comm _ c]
  exact hm

end
end OnePatch.Angular
