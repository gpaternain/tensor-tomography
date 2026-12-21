import FourierMoments

/-! Uniform control of the physical derivative integrals for a common
compact slope support. No regularity in the family parameter is needed. -/

namespace OnePatch.Angular
open MeasureTheory Module
open scoped ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The sum of derivative L¹ norms through order m. -/
def slopeCost (m : ℕ) (a : E → ℂ) : ℝ :=
  ∑ n ∈ Finset.range (m+1), ∫ q, ‖iteratedFDeriv ℝ n a q‖

theorem slopeCost_nonneg (m : ℕ) (a : E → ℂ) : 0 ≤ slopeCost m a :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _

theorem slopeCost_zero_le (m : ℕ) (a : E → ℂ) : (∫ q, ‖a q‖) ≤ slopeCost m a := by
  have h := Finset.single_le_sum (f := fun n => ∫ q, ‖iteratedFDeriv ℝ n a q‖)
    (fun n _ => integral_nonneg fun _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.succ_pos m))
  simpa only [slopeCost, norm_iteratedFDeriv_zero] using h

theorem slopeCost_bound (m : ℕ) {a : E → ℂ} {S : Set E} {A : ℝ} (hS : IsCompact S)
    (ha : tsupport a ⊆ S) (hA : ∀ n ≤ m, ∀ q ∈ S, ‖iteratedFDeriv ℝ n a q‖ ≤ A) :
    slopeCost m a ≤ (m + 1 : ℝ) * (A * volume.real S) := by
  calc
    _ ≤ ∑ _n ∈ Finset.range (m+1), A * volume.real S := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hg : ∀ q ∉ S, ‖iteratedFDeriv ℝ n a q‖ = 0 := by
        intro q hq
        rw [norm_eq_zero]
        exact by_contra fun h => hq (ha (support_iteratedFDeriv_subset n h))
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg]
      apply (le_abs_self _).trans
      rw [← Real.norm_eq_abs]
      refine norm_setIntegral_le_of_norm_le_const hS.measure_lt_top fun q hq => ?_
      rw [norm_norm]
      exact hA n (Finset.mem_range_succ_iff.mp hn) q hq
    _ = _ := by simp

theorem slope_derivative_integrable {a : E → ℂ} (ha : ContDiff ℝ ∞ a)
    (hs : HasCompactSupport a) (k n : ℕ) :
    Integrable (fun q => ‖q‖ ^ k * ‖iteratedFDeriv ℝ n a q‖) := by
  have hc : Continuous (iteratedFDeriv ℝ n a) :=
    ha.continuous_iteratedFDeriv (mod_cast le_top)
  apply ((continuous_norm.pow k).mul hc.norm).integrable_of_hasCompactSupport
  exact HasCompactSupport.mul_left (f := fun q => ‖q‖ ^ k)
    (hs.iteratedFDeriv (𝕜 := ℝ) n).norm

end
end OnePatch.Angular
