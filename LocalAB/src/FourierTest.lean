import FourierSchwartzSlope
import FourierMultiplier

/-! A version with no integrability hypotheses on a Schwartz test. -/
namespace OnePatch.Angular
open MeasureTheory
open scoped FourierTransform ContDiff SchwartzMap
noncomputable section
set_option maxHeartbeats 1200000

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- The physical Schwartz test need not have compact support. For a
smooth compact test use compactSlopeTest to obtain v. -/
theorem schwartz_slope_multiplier (N : ℕ) (b j : ℝ) {s t κ A B : ℝ}
    (hs : 1 ≤ s) (ht : |t| ≤ 1/4) (hk : 0 ≤ κ)
    {S : Set E} (hS : IsCompact S) {c : ℂ} (hc : ‖c‖ ≤ A)
    {a : E → ℂ} (ha : ContDiff ℝ ∞ a) (hp : tsupport a ⊆ S)
    (hd : ∀ n ≤ momentOrder E b j, ∀ q ∈ S, ‖iteratedFDeriv ℝ n a q‖ ≤ B)
    (v : 𝓢(E,H)) :
    let w : E → ℝ := slopeWeight N κ s t b j
    let g := 𝓕 (fun q => (c + a q) • v q)
    Integrable (fun x => ‖w x • g x‖ ^ 2) ∧
    (∫ x, ‖w x • g x‖ ^ 2) ≤ slopeMultiplierSq b j A B S * ∫ x, ‖w x • 𝓕 v x‖ ^ 2 :=
  uniform_slope_multiplier N b j hs ht hk hS hc ha hp hd v.integrable
    (weighted_schwartz_fourier N b j hs ht hk v)

theorem slopeMultiplierSq_scale (b j A B δ : ℝ) (S : Set E) :
    slopeMultiplierSq b j (A * δ) (B * δ) S = slopeMultiplierSq b j A B S * δ ^ 2 := by
  unfold slopeMultiplierSq multiplierBound
  ring

end
end OnePatch.Angular
