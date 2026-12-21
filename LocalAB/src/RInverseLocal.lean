import RInverseSplit
import RInverseL2

/-! Separation of inverse powers controls the error of the actual
approximants. The tail input need only agree with the filter away
from a region on which the filter is already small. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 185000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*} (w : Setting Ψ)


theorem inverse_local_power (R : Family E Ψ) (u v : Test E) (a : ℝ)
    (hr : ∀ f, ‖action w R f‖ ≤ ‖f‖)
    (hsep : ∀ l : ℕ, ‖action w R (action w (Binv E Ψ ^ l) v)‖ ≤
      Real.exp (-a * s w) * (2 / (s w)^2) ^ l * ‖v‖) (l : ℕ) :
    ‖action w R (action w (Binv E Ψ ^ l) u)‖ ≤
      (2 / (s w)^2) ^ l * (‖u-v‖ + Real.exp (-a * s w) * ‖v‖) := by
  have hs := zero_lt_one.trans_le (s_one w)
  have hi : ((s w)^2)⁻¹ ≤ 2/(s w)^2 := by
    rw [← one_div]
    gcongr
    norm_num
  have hl := (hr (action w (Binv E Ψ ^ l) (u-v))).trans (inverse_L2 w l (u-v))
  have ha := hl.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hi l) (norm_nonneg _))
  have he : action w R (action w (Binv E Ψ ^ l) u) =
      action w R (action w (Binv E Ψ ^ l) (u-v)) +
      action w R (action w (Binv E Ψ ^ l) v) := by rw [← map_add,← map_add,sub_add_cancel]
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add ha (hsep l)).trans_eq (by ring))

theorem inverse_decay {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < 1/2 ∧ ∀ (w : Setting Ψ) (R : Family E Ψ) (u v : Test E) (a : ℝ),
      (∀ f, ‖action w R f‖ ≤ ‖f‖) →
      (∀ l : ℕ, ‖action w R (action w (Binv E Ψ ^ l) v)‖ ≤
        Real.exp (-a * s w) * (2 / (s w)^2) ^ l * ‖v‖) →
      ‖action w R (u - inverseApprox w d u)‖ ≤
        Real.exp (ε*w.N) * (2^8 * (‖action w (filterOp E Ψ) u-v‖ + Real.exp (-a * s w)*‖v‖)) := by
  obtain ⟨d,hd,hd',H⟩ := discarded_rate (Ψ := Ψ) hε
  refine ⟨d,hd,hd',?_⟩
  intro w R u v a hr hsep
  exact (inverseApprox_local w u R (by positivity : 0 ≤ ‖action w (filterOp E Ψ) u-v‖ +
    Real.exp (-a * s w)*‖v‖) (fun j _ => inverse_local_power w R _ v a hr hsep (j+8))).trans
      (mul_le_mul_of_nonneg_right (H w) (by positivity))
end
end OnePatch.Angular.Calculus.Realization
