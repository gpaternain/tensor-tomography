import JSeriesBounds
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Sum the diagonal Taylor series by restriction to a complex line. -/
namespace OnePatch.Midpoint
open Metric Filter Function
open scoped ContDiff Topology NNReal ENNReal
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6000
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {R M : ℝ} {f : Z → ℂ}


theorem cTaylor_sum (hR : 0 < R) (hs : ContDiffOn ℂ ∞ f (ball 0 R))
    {v : Z} (hv : ‖v‖ < R/2) :
    HasSum (fun n => cTaylor f n (fun _ => v)) (f v) := by
  let L := ContinuousLinearMap.toSpanSingleton ℂ v
  have ho : IsOpen (L ⁻¹' ball (0:Z) R) := isOpen_ball.preimage L.continuous
  have h0 : L 0 ∈ ball (0:Z) R := by rw [map_zero]; exact mem_ball_self hR
  have hm : Set.MapsTo L (closedBall (0:ℂ) (↑(2:ℝ≥0))) (ball (0:Z) R) := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw
    norm_num at hw
    rw [mem_ball_zero_iff]
    change ‖w • v‖ < R
    rw [norm_smul]
    nlinarith [norm_nonneg v]
  have hd := (hs.differentiableOn (by simp)).comp L.differentiable.differentiableOn hm
  have h := (hd.hasFPowerSeriesOnBall (R:=2) (by norm_num)).hasSum_iteratedFDeriv
      (y:=1) (by rw [Metric.emetric_ball_nnreal, mem_ball_zero_iff,norm_one]; norm_num)
  have h1 : L 1 = v := one_smul ℂ v
  simp only [zero_add,Function.comp_apply,h1] at h
  convert h using 1
  funext n
  symm
  have hw := L.iteratedFDerivWithin_comp_right hs isOpen_ball.uniqueDiffOn
      ho.uniqueDiffOn h0 (i := n) (by norm_cast; exact le_top)
  rw [iteratedFDerivWithin_of_isOpen n ho (show (0:ℂ) ∈ L ⁻¹' ball 0 R from h0),
     iteratedFDerivWithin_of_isOpen n isOpen_ball h0,map_zero] at hw
  rw [hw]
  change _ • (iteratedFDeriv ℂ n f 0) (fun _ => L 1) = _
  rw [h1]
  rfl

theorem cTaylor_series (hR : 0 < R) (hm : 0 ≤ M)
    (hs : ContDiffOn ℂ ∞ f (ball 0 R)) (hb : ∀ z ∈ ball 0 R, ‖f z‖ ≤ M) :
    HasFPowerSeriesOnBall f (cTaylor f) 0 (ENNReal.ofReal (R / (4 * Real.exp 1))) := by
  have hp : 0 < R / (4 * Real.exp 1) := by positivity
  refine ⟨?_, ENNReal.ofReal_pos.mpr hp, ?_⟩
  · rw [ENNReal.ofReal_eq_coe_nnreal hp.le]
    exact (cTaylor f).le_radius_of_bound (r := ⟨_,hp.le⟩) M (taylor_bound hR hm hs hb)
  · intro v hv
    rw [EMetric.mem_ball, edist_lt_ofReal,dist_zero_right] at hv
    rw [zero_add]
    apply cTaylor_sum hR hs
    exact hv.trans_le (div_le_div_of_nonneg_left hR.le (by norm_num)
      (by linarith [Real.add_one_le_exp 1]))

end
end OnePatch.Midpoint
