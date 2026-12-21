import FourierDecay
import FourierUniform

/-! The weighted slope multiplier estimate in §3 for complex Banach
space valued input. We give both L¹ derivative and uniform derivative
versions. The constants are independent of N, κ, s, t. -/

namespace OnePatch.Angular
open MeasureTheory
open scoped FourierTransform ContDiff
noncomputable section
set_option maxHeartbeats 1200000
attribute [local instance 101] secondCountableTopologyEither_of_left

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- Multiplication in physical slope space, measured in weighted frequency
L². The price of the compact part involves derivatives through order
⌈2|b| + |j| + dim E + 1⌉. -/
theorem weighted_slope_multiplier (N : ℕ) (b j : ℝ) {s t κ A D : ℝ}
    (hs : 1 ≤ s) (ht : |t| ≤ 1/4) (hk : 0 ≤ κ)
    {c : ℂ} (hc : ‖c‖ ≤ A) {a : E → ℂ} (ha : ContDiff ℝ ∞ a)
    (hp : HasCompactSupport a) (hd : slopeCost (momentOrder E b j) a ≤ D)
    {u : E → H} (hu : Integrable u)
    (h₂ : Integrable (fun z => ‖slopeWeight N κ s t b j z • 𝓕 u z‖ ^ 2)) :
    let w : E → ℝ := slopeWeight N κ s t b j
    let g := 𝓕 (fun q => (c + a q) • u q)
    Integrable (fun x => ‖w x • g x‖ ^ 2) ∧
    (∫ x, ‖w x • g x‖ ^ 2) ≤
      2 * (A ^ 2 + multiplierBound E b j (2 ^ momentOrder E b j * D) ^ 2) *
        ∫ x, ‖w x • 𝓕 u x‖ ^ 2 := by
  obtain ⟨h₀,h₁⟩ := slope_fourier_bounds _ ha hp hd
  exact weighted_multiplier_decay N b j hs ht hk hc ha.continuous hp h₀ h₁ hu h₂

/-- A common bound on the squared norm for all multipliers supported,
apart from a constant of norm at most A, on the same compact set S with
derivatives of the compact part bounded by B. -/
def slopeMultiplierSq (b j A B : ℝ) (S : Set E) : ℝ :=
  let m := momentOrder E b j
  2 * (A ^ 2 + multiplierBound E b j (2 ^ m * ((m + 1 : ℝ) * (B * volume.real S))) ^ 2)

theorem uniform_slope_multiplier (N : ℕ) (b j : ℝ) {s t κ A B : ℝ}
    (hs : 1 ≤ s) (ht : |t| ≤ 1/4) (hk : 0 ≤ κ)
    {S : Set E} (hS : IsCompact S) {c : ℂ} (hc : ‖c‖ ≤ A)
    {a : E → ℂ} (ha : ContDiff ℝ ∞ a) (hp : tsupport a ⊆ S)
    (hd : ∀ n ≤ momentOrder E b j, ∀ q ∈ S, ‖iteratedFDeriv ℝ n a q‖ ≤ B)
    {u : E → H} (hu : Integrable u)
    (h₂ : Integrable (fun z => ‖slopeWeight N κ s t b j z • 𝓕 u z‖ ^ 2)) :
    let w : E → ℝ := slopeWeight N κ s t b j
    let g := 𝓕 (fun q => (c + a q) • u q)
    Integrable (fun x => ‖w x • g x‖ ^ 2) ∧
    (∫ x, ‖w x • g x‖ ^ 2) ≤ slopeMultiplierSq b j A B S * ∫ x, ‖w x • 𝓕 u x‖ ^ 2 := by
  have h : HasCompactSupport a := hS.of_isClosed_subset (isClosed_tsupport _) hp
  exact weighted_slope_multiplier N b j hs ht hk hc ha h
    (slopeCost_bound _ hS hp hd) hu h₂

end
end OnePatch.Angular
