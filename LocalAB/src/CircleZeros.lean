import Laurent
import Mathlib.Analysis.Analytic.Uniqueness

/-! Endpoint matching and inheritance of vanishing for the canonical circle trace. -/
namespace OnePatch.Physical.Geometry.Contour
open OnePatch.Laurent OnePatch.Laurent.Circle Real Filter Topology
open scoped BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1200000

variable {T : ℝ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℝ × V → ℂ} {P : FormalMultilinearSeries ℝ (ℝ × V) ℂ}

/-- Only the diagonal terms of the formal series are needed. -/
theorem boundary_zero (hT : 0 < T) (rank : ℕ) (b : V)
    (hf : HasFPowerSeriesAt F P 0) (hz : ∀ᶠ z in 𝓝 0, F z = 0) :
    boundary hT rank P b = 0 := by
  have hp : HasFPowerSeriesAt 0 P 0 := hf.congr hz
  have ha (n : ℕ) : term P n (1,b) = 0 := hp.apply_eq_zero n (1,b)
  have hm (n : ℕ) : mono hT ((rank : ℤ)-1-n) (term P n (1,b)) = 0 := by
    ext θ
    rw [mono_apply, ha, smul_zero]
    rfl
  simp only [boundary, hm, tsum_zero]

theorem integral_zero (hT : 0 < T) (rank : ℕ) (b : V)
    (hf : HasFPowerSeriesAt F P 0) (hz : ∀ᶠ z in 𝓝 0, F z = 0) (η : ℝ) :
    integral T (boundary hT rank P b) η = 0 := by
  rw [boundary_zero hT rank b hf hz, ← transform_eq_integral hT]
  simp [Laurent.Contour.transform]

theorem boundary_endpoints (hT : 0 < T) (rank : ℕ)
    {b : V} (large : T⁻¹ • ((1,b) : ℝ × V) ∈ EMetric.ball 0 P.radius) :
    boundary hT rank P b (2*π) = boundary hT rank P b 0 := by
  have h := expansion hT rank P b large
  have h₀ := (BoundedContinuousFunction.evalCLM ℂ (0 : ℝ)).hasSum h
  have h₂ := (BoundedContinuousFunction.evalCLM ℂ (2*π)).hasSum h
  apply h₂.unique
  apply h₀.congr_fun
  intro n
  change mono hT ((rank : ℤ)-1-n) (term P n (1,b)) (2*π) =
    mono hT ((rank : ℤ)-1-n) (term P n (1,b)) 0
  simp [mono_apply, point, Complex.exp_two_pi_mul_I]

end
end OnePatch.Physical.Geometry.Contour
