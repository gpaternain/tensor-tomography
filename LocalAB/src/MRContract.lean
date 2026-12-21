import MWSingle
import RLocalSeparator

/-! A contraction estimate for every number of ratio steps. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Real OnePatch.Packets
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6500
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
variable {Ψ : ℝ → Type*} {C : Coefficients E Ψ}
    {U : (Family E Ψ)ˣ} {P F χ D : Family E Ψ}

variable {w : Setting Ψ}

theorem Separator.iterates (h : Separator U w) (k : ℕ) (v : Test E) :
    ‖action w (U.val : Family E Ψ) (action w ((ratioOp E Ψ)^k) v)‖ ≤
      ‖action w (U.val : Family E Ψ) v‖ := by
  induction k with
  | zero => rw [pow_zero]; exact le_rfl
  | succ k ih =>
    rw [pow_succ']
    exact (h.ratio_contraction _).trans ih

theorem Separator.complement (h : Separator U w) (v : Test E) :
    ‖action w (U.val : Family E Ψ) (action w (1-ratioOp E Ψ) v)‖ ≤
      2 * ‖action w (U.val : Family E Ψ) v‖ := by
  change ‖action w (U.val : Family E Ψ) (v - action w (ratioOp E Ψ) v)‖ ≤ _
  rw [map_sub,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (h.ratio_contraction v))

theorem act_pair (P Q : Family E Ψ) (v : Test E) :
    action w (P*Q) v = action w P (action w Q v) := rfl

theorem Separator.remainder (h : Separator U w) (k : ℕ) (v : Test E) :
    ‖action w (U.val : Family E Ψ) (action w
      ((1-ratioOp E Ψ)^2 * (ratioOp E Ψ)^k) v)‖ ≤
      4 * ‖action w (U.val : Family E Ψ) v‖ := by
  let z := action w ((ratioOp E Ψ)^k) v
  rw [sq,act_pair,act_pair]
  refine (h.complement (action w (1-ratioOp E Ψ) z)).trans ?_
  have hb := (h.complement z).trans (mul_le_mul_of_nonneg_left (h.iterates k v) (by norm_num))
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by rw [← mul_assoc]; norm_num)

end
end OnePatch.Angular.Calculus.Realization
