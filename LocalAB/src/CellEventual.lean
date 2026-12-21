import CellGrowth

/-! Remove the lower frequency and weight thresholds from the interface.
A uniform exclusion for all sufficiently large exponents suffices. -/
open Real MeasureTheory Filter
namespace OnePatch.Bridge
noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [Nonempty ι]
    {C T R₀ : ℝ} (b : Boxes Ω ι C T)

/-- The exponent comes first so the bound may be applied to any
rescaling or local data at this exponent. -/
def EventuallyExcluded (R₀ : ℝ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ (j : ℕ) (i : ι), b.L j i = L →
    M b j / 2 < score b j i → R₀ < b.R i → L < 8*T*b.R i → False

omit [Nonempty ι] in
theorem threshold_of_eventual (h : EventuallyExcluded b R₀) :
    ∃ L₀, 8*T*R₀ ≤ L₀ ∧ 0 ≤ L₀ ∧ NoSelected b L₀ R₀ := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 h
  refine ⟨max L (max (8*T*R₀) 0), (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _), ?_⟩
  intro j i hscore hlarge
  exact hL _ ((le_max_left _ _).trans hlarge.le) j i rfl hscore

theorem polynomial_of_eventual (hc : 0 < C) (ht : 0 ≤ T) (h : EventuallyExcluded b R₀) :
    ∃ k : ℕ, ∀ R : ℝ, 1 ≤ R → ∃ j : ℕ,
      R^2 ≤ (2:ℝ)^j ∧ (2:ℝ)^j ≤ 2*R^2 ∧ M b j ≤ M b 0 * (2*R^2)^k := by
  obtain ⟨_,hr,h₀,hnone⟩ := threshold_of_eventual b h
  exact polynomial_of_exclusion b hc ht hr h₀ hnone

end
end OnePatch.Bridge

namespace OnePatch.Growth
open Bridge
noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [Nonempty ι]
    {C T R₀ : ℝ} {W : Type*} [NormedAddCommGroup W]

theorem shells_of_eventual (b : Boxes Ω ι C T)
    (hc : 0 < C) (ht : 0 ≤ T) (h : EventuallyExcluded b R₀)
    {f : ℝ → W} (hf : Continuous f) (he : ∀ η, ‖f (-η)‖ = ‖f η‖)
    (hv : Interior b f) :
    ∃ (k : ℕ) (P : ℝ), ∀ l : ℕ, (∫ η in Dyadic.shell l, ‖f η‖^2) ≤ P * ((2:ℝ)^l)^k := by
  obtain ⟨_,hr,h₀,hnone⟩ := threshold_of_eventual b h
  exact shells_of_exclusion b hc ht hr h₀ hnone hf he hv

theorem weighted_of_eventual (b : Boxes Ω ι C T)
    (hc : 0 < C) (ht : 0 ≤ T) (h : EventuallyExcluded b R₀)
    {f : ℝ → W} (hf : Continuous f) (he : ∀ η, ‖f (-η)‖ = ‖f η‖)
    (hv : Interior b f) :
    ∃ k : ℕ, Integrable (fun η => (Dyadic.weight k η * ‖f η‖)^2) := by
  obtain ⟨_,hr,h₀,hnone⟩ := threshold_of_eventual b h
  exact weighted_of_exclusion b hc ht hr h₀ hnone hf he hv

theorem support_of_eventual [NormedSpace ℂ W] [CompleteSpace W] {μ : Measure ℝ} [SFinite μ]
    (d : Gaussian.Data W μ T) (b : Boxes Ω ι C T)
    (hc : 0 < C) (ht : 0 < T) (h : EventuallyExcluded b R₀)
    (he : ∀ η, ‖d.K (-η)‖ = ‖d.K η‖) (hv : Interior b d.K) :
    ∃ k : ℕ, ∀ ψ : ℝ → ℂ, Integrable ψ → Continuous ψ →
      (∀ t, ψ t ≠ 0 → 2*T ≤ |t|) →
      Integrable (fun η => (‖Gaussian.test ψ η‖ / Dyadic.weight k η)^2) →
      (∫ η, Gaussian.test ψ η • d.K η) = 0 := by
  obtain ⟨_,hr,h₀,hnone⟩ := threshold_of_eventual b h
  exact support_of_exclusion d b hc ht hr h₀ hnone he hv

end
end OnePatch.Growth
