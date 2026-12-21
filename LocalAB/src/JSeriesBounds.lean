import JMixedCauchy
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Data.Complex.Exponential

/-! Cauchy bounds at the origin for a function smooth over the complex
numbers. A fixed radius suffices for its normed Taylor coefficients. -/
namespace OnePatch.Midpoint
open Metric Filter Function
open scoped ContDiff Topology NNReal ENNReal
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6000
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {R M : ℝ} {f : Z → ℂ}

private theorem inner_bounds (hR : 0 < R) (hm : 0 ≤ M)
    (hs : ContDiffOn ℂ ∞ f (ball 0 R)) (hb : ∀ z ∈ ball 0 R, ‖f z‖ ≤ M)
    (n : ℕ) (hn : 0 < n) :
    ‖iteratedFDeriv ℂ n f 0‖ ≤ M * (4 * (n : ℝ) / R)^n := by
  let d := R / (2*(n : ℝ))
  have hd : 0 < d := by unfold d; positivity
  have ht : ∀ k : ℕ, ∀ z ∈ ball (0:Z) (R - k*d),
      ‖iteratedFDeriv ℂ k f z‖ ≤ M * (4 * (n : ℝ) / R)^k := by
    intro k
    induction k with
    | zero =>
      intro z hz
      simp only [Nat.cast_zero,zero_mul,sub_zero] at hz
      simpa only [norm_iteratedFDeriv_zero,pow_zero,mul_one] using hb z hz
    | succ k ih =>
      intro z hz
      have hk : R - (↑(k+1:ℕ):ℝ)*d < R - k*d := by push_cast; linarith
      have hl : R - k*d ≤ R := sub_le_self _ (by positivity)
      have hd' : DifferentiableOn ℂ (iteratedFDeriv ℂ k f) (ball 0 (R-k*d)) := by
        intro w hw
        have ha := hs.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hl hw))
        exact ((ha.iteratedFDeriv_right (i := k) (m := 1)
          (by norm_cast; exact le_top)).differentiableAt (by simp)).differentiableWithinAt
      rw [← norm_fderiv_iteratedFDeriv]
      refine (inner_cauchy hk (by positivity) hd' ih hz).trans_eq ?_
      rw [pow_succ]
      push_cast
      have he : R - k*d - (R - (k+1)*d) = d := by ring
      rw [he]
      unfold d
      have hnp : 0 < (n:ℝ) := by positivity
      field_simp; ring
  have he : (n:ℝ)*d = R/2 := by
    unfold d
    have hnp : 0 < (n:ℝ) := by positivity
    field_simp; ring
  exact ht n _ (mem_ball_self (by rw [he]; linarith))

def cTaylor (f : Z → ℂ) : FormalMultilinearSeries ℂ Z ℂ :=
  fun n => (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n f 0

theorem taylor_bound (hR : 0 < R) (hm : 0 ≤ M)
    (hs : ContDiffOn ℂ ∞ f (ball 0 R)) (hb : ∀ z ∈ ball 0 R, ‖f z‖ ≤ M)
    (n : ℕ) : ‖cTaylor f n‖ * (R / (4 * Real.exp 1))^n ≤ M := by
  by_cases hn : n = 0
  · subst n
    simpa [cTaylor] using hb 0 (mem_ball_self hR)
  have hne := Nat.pos_of_ne_zero hn
  have h := Real.pow_div_factorial_le_exp n (Nat.cast_nonneg (α := ℝ) n) n
  have hnrm : ‖cTaylor f n‖ = (n.factorial:ℝ)⁻¹ * ‖iteratedFDeriv ℂ n f 0‖ := by
    exact (norm_smul ((n.factorial:ℂ)⁻¹) (iteratedFDeriv ℂ n f 0)).trans
      (by rw [norm_inv,Complex.norm_natCast])
  rw [hnrm]
  calc
    _ ≤ ((n.factorial:ℝ)⁻¹ * (M * (4*(n:ℝ)/R)^n)) * (R / (4 * Real.exp 1))^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (inner_bounds hR hm hs hb n hne) (by positivity)) (by positivity)
    _ = M * (((n:ℝ)^n / n.factorial) / Real.exp n) := by
      rw [mul_assoc, mul_assoc,← mul_pow]
      rw [show 4*(n:ℝ)/R * (R/(4*Real.exp 1)) = (n:ℝ)/Real.exp 1 by field_simp; ring,
        div_pow,← Real.exp_nat_mul,mul_one]
      ring
    _ ≤ M := mul_le_of_le_one_right hm (div_le_one_of_le₀ h (Real.exp_pos _).le)

end
end OnePatch.Midpoint
