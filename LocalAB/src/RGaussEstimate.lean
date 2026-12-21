import RGaussRemove
import RGaussBump

/-! Full fibre estimate for compactly supported smooth physical inputs. -/
open MeasureTheory MeasureTheory.Measure Filter Module Real Set
open scoped RealInnerProductSpace

namespace OnePatch.Packets
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open Leakage
open scoped ContDiff
set_option maxHeartbeats 1800000

def inputCost (S : Set E) (C M N : ℝ) :=
  amp (finrank ℝ E) C M * (2 * ((√N ^ finrank ℝ E)^2 *
    (4 * (((volume.restrict S).real univ * √(8 * π) ^ finrank ℝ E * √π ^ finrank ℝ E) /
    jac (finrank ℝ E)) ^ 2) + (√(π/C) ^ finrank ℝ E)^2))

theorem low_mono {f : E → ℂ} (hi : Integrable f) {s t : ℝ} (hst : s ≤ t) :
    lowMass s f ≤ lowMass t f := by
  refine integral_mono (low_int hi s) (low_int hi t) (fun ξ => ?_)
  dsimp only [low]
  by_cases hp : ‖ξ‖ ≤ s
  · rw [if_pos hp, if_pos (hp.trans hst)]
  · rw [if_neg hp, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

theorem correction_cost {C M N s : ℝ} (hN : 0 < N) (hs : 0 < s)
    {S : Set E} {f : E → ℂ} (hi : Integrable f) :
    amp (finrank ℝ E) C M * correctionBudget S C N s f ≤
    inputCost S C M N * (lowMass (4*s) f + exp (-s^2/(N*C)) * fullMass f) := by
  have he : exp (-10*N) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have hl : 0 ≤ lowMass (2*s) f := integral_nonneg (fun _ => sq_nonneg _)
  have hm : 0 ≤ fullMass f := integral_nonneg (fun _ => sq_nonneg _)
  have ht : exp (-10*N)^2 * lowMass (2*s) f ≤
      lowMass (4*s) f + exp (-s^2/(N*C)) * fullMass f := by
    refine (mul_le_of_le_one_left hl (pow_le_one₀ (exp_pos _).le he)).trans ?_
    exact (low_mono hi (by linarith : 2*s ≤ 4*s)).trans
      (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le hm))
  have hp := mul_le_mul_of_nonneg_left ht (sq_nonneg (√(π/C) ^ finrank ℝ E))
  unfold inputCost correctionBudget leakBudget
  rw [mul_assoc (amp _ _ _)]
  apply mul_le_mul_of_nonneg_left _ (by unfold amp; positivity)
  linarith only [hp]

theorem loss_nonneg (K : E → ℂ) (C M L s : ℝ) : 0 ≤ loss K C M L s := by
  unfold loss jac
  positivity

theorem loss_scale (K : E → ℂ) (C M L s : ℝ) : loss K C M L s = loss K C M L 1 / s^2 := by
  unfold loss
  rw [inv_one,one_mul,div_eq_mul_inv,← inv_pow]
  ring

theorem loss_absorb {A : ℝ} {n : ℕ} (hn : 1 ≤ n) (hA : 0 < A) (K : E → ℂ) (C M L : ℝ)
    (h : 9 * loss K C M L 1 ≤ A^2) : (8+(n : ℝ))*√(loss K C M L (A*n))^2 ≤ 1 := by
  have h₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h₂ : 0 < (n : ℝ) := by linarith
  rw [Real.sq_sqrt (loss_nonneg _ _ _ _ _),loss_scale,← mul_div_assoc,
    div_le_iff₀ (by positivity), one_mul, mul_pow]
  have hx : 8+(n : ℝ) ≤ 9*(n : ℝ)^2 := by nlinarith
  exact (mul_le_mul_of_nonneg_right hx (loss_nonneg _ _ _ _ _)).trans
    (by linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (n:ℝ))])

variable {ψ : E → ℝ} {a : E → E} {C M L N : ℝ} (h : SlopeCutoff ψ a C M L)
include h in
theorem SlopeCutoff.main (hN : 0 < N) {s : ℝ} (hs : 0 < s)
    {S : Set E} [IsFiniteMeasure (volume.restrict S)]
    (he : ∀ y, y ∉ S → ψ y = -10 ∧ a y = 0)
    {K : E → ℂ} (hk : CutKernel K)
    {f : E → ℂ} (hc : ContDiff ℝ ∞ f) (hp : HasCompactSupport f) :
    lowMass s (attenuate ψ N f) ≤
      inputCost S C M N * (lowMass (4*s) f + exp (-s^2/(N*C)) * fullMass f) +
      loss K C M L s * ∫ x, ‖attenuate ψ N f x‖ ^ 2 := by
  have hi := hc.continuous.integrable_of_hasCompactSupport hp (μ := volume)
  have hv : Continuous (attenuate ψ N f) :=
    (Complex.continuous_ofReal.comp ((continuous_const.mul h.continuous).rexp)).mul hc.continuous
  have hvp : HasCompactSupport (attenuate ψ N f) :=
    hp.mul_left (f := fun x => (exp (N * ψ x) : ℂ))
  have hvi := hv.integrable_of_hasCompactSupport hvp (μ := volume)
  have hv₂ := (hv.norm.pow 2).integrable_of_hasCompactSupport (hvp.norm.comp_left (g := fun t : ℝ => t^2) (by simp))
    (μ := volume)
  obtain ⟨B,hb⟩ := hvp.exists_bound_of_continuous hv
  have hh := h.remove hN hs hk hv hvi hv₂ hb
  refine hh.trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_left
    (h.corrected_low hN hs.le he hc.continuous hi (compact_analysis hc hp))
    (by unfold amp; positivity : 0 ≤ amp (finrank ℝ E) C M)).trans ?_
  exact correction_cost hN hs hi

end
end OnePatch.Packets
