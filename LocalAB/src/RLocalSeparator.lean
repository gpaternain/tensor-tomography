import RLocalFar
import RPowerEnergy

/-! The ratio B/T stays contractive after separation by a weight.
Only the accretivity of the conjugate of B is needed. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4400
set_option synthInstance.maxHeartbeats 180000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*} (w : Setting Ψ)

variable {w} {U : (Family E Ψ)ˣ}

theorem Separator.ratio_contraction (h : Separator U w) (v : Test E) :
    ‖action w (U.val : Family E Ψ) (action w (ratioOp E Ψ) v)‖ ≤
    ‖action w (U.val : Family E Ψ) v‖ := by
  let y := action w (Tinv E Ψ) v
  let t := action w (U.val : Family E Ψ) y
  let x := action w (U.val : Family E Ψ) (action w (ratioOp E Ψ) v)
  have he : action w (conjugate U (baseB E Ψ)) t = x := by
    change action w (conjugate U (baseB E Ψ) * (U.val : Family E Ψ)) y = _
    rw [push]
    rfl
  have ha := h.coercive t
  rw [he] at ha
  have hp : 0 ≤ ⟪x,t⟫ := le_trans (by positivity) ha
  have hx : x = action w (U.val : Family E Ψ) v - gap w • t := by
    unfold x
    rw [ratio_resolvent,map_sub]
    exact congrArg (fun z => action w (U.val : Family E Ψ) v - z)
      (map_smul ((U.val : Family E Ψ) w).val.1 (gap w) y)
  change ‖x‖ ≤ _
  rw [← sub_add_cancel (action w (U.val : Family E Ψ) v) (gap w • t),← hx]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_add_sq_real,real_inner_smul_right]
  linarith only [mul_nonneg (gap_nonneg w) hp,sq_nonneg ‖gap w • t‖]

theorem Separator.filter_contract (h : Separator U w) (v : Test E) :
    ‖action w (U.val : Family E Ψ) (action w (filterOp E Ψ) v)‖ ≤
    ‖action w (U.val : Family E Ψ) (action w ((baseB E Ψ)^8) v)‖ := by
  rw [filter_right]
  suffices ∀ n : ℕ, ∀ y, ‖action w (U.val : Family E Ψ) (action w ((ratioOp E Ψ)^n) y)‖ ≤
      ‖action w (U.val : Family E Ψ) y‖ from this w.N _
  intro n y
  induction n with
  | zero => rw [pow_zero]; exact le_rfl
  | succ n ih =>
    rw [pow_succ']
    exact (h.ratio_contraction _).trans ih

end
end OnePatch.Angular.Calculus.Realization
