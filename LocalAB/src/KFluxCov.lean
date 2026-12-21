import KFlux
import KFluxColumn
import KTranspose

/-! The pointwise trace of the covariant derivative implies weighted
orthogonality to every symmetrized derivative with zero boundary values. -/
namespace OnePatch.AllRanks
open Set MeasureTheory Metric
open OnePatch.RankTwo (Frame coordDiv densityMeasure)
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 160000

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {k : ℕ} {d : E → ℝ} {f : E → E [×(k+1)]→L[ℝ] ℝ} {g : Frame E} {O : Set E}

theorem solenoidal_of_covariant (hd : ContDiff ℝ ∞ d) (hf : ContDiff ℝ ∞ f)
    (hσ : ContDiff ℝ ∞ g.σ)
    (metric : ∀ x ∈ O, ∀ v w u, ⟪u, g.Γ x v w⟫ = -⟪w, g.Γ x v u⟫)
    (volume : ∀ x ∈ O, ∀ i, coordDiv e (fun y => d y • g.σ y (e i)) x =
      d x * ∑ j, ⟪e j, g.Γ x (e j) (e i)⟫)
    (h : CovariantSolenoidal e g f O) : Solenoidal e d g f O := by
  intro x hx B
  rw [transpose_connection e g f x (d x) B (metric x hx),← sub_eq_add_neg,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro j _
  rw [← sub_mul,div_column e hd hf hσ x (metric x hx) (volume x hx),
    ← mul_sub,← Finset.sum_sub_distrib]
  have hz := h x hx j
  simp only [trace_slot,Function.comp_apply] at hz
  rw [hz,mul_zero,zero_mul]

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem weak_ball_covariant (hp : ∀ x ∈ ball (0:E) 1, 0 < d x)
    (hd : ContDiff ℝ ∞ d) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x ∈ ball (0:E) 1, Polarization.Symmetric (f x))
    (hσ : ContDiff ℝ ∞ g.σ)
    (metric : ∀ x ∈ ball (0:E) 1, ∀ v w u, ⟪u, g.Γ x v w⟫ = -⟪w, g.Γ x v u⟫)
    (volume : ∀ x ∈ ball (0:E) 1, ∀ i, coordDiv e (fun y => d y • g.σ y (e i)) x =
      d x * ∑ j, ⟪e j, g.Γ x (e j) (e i)⟫)
    (h : CovariantSolenoidal e g f (ball (0:E) 1)) :
    ∀ a : E → E [×k]→L[ℝ] ℝ, ContDiff ℝ ∞ a → (∀ x ∈ sphere (0:E) 1, a x = 0) →
      (∫ x : ball (0:E) 1, pair e.toBasis (f x.val) (Covariant.ds g a x.val)
        ∂densityMeasure μ (ball (0:E) 1) d) = 0 :=
  weak_ball_density e μ hp hd hf hs hσ (solenoidal_of_covariant e hd hf hσ metric volume h)

end
end OnePatch.AllRanks
