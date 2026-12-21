import JSeriesLine
import JChartSeries
import JMixedCircle
import JTarget

/-! A simultaneous radius for the real Taylor series of all fibres. -/
namespace OnePatch.Midpoint
open Metric Filter Function
open scoped ContDiff Topology NNReal ENNReal
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6000

open OnePatch.Physical.Geometry.Contour

theorem common_series {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : ℕ} {u : X × (Fin p → ℝ) → ℂ} (h : Joint u) :
    ∃ (r : ℝ) (P : X → FormalMultilinearSeries ℝ (Fin p → ℝ) ℂ),
      0 < r ∧ ∀ x ∈ Metric.ball 0 r,
        HasFPowerSeriesOnBall (fun y => u (x,y)) (P x) 0 (ENNReal.ofReal r) := by
  obtain ⟨W,R,hR,_,wh,wreal⟩ := h
  let L : (Fin p → ℝ) →L[ℝ] (Fin p → ℂ) :=
    ContinuousLinearMap.pi fun i : Fin p =>
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj i : (Fin p → ℝ) →L[ℝ] ℝ)
  have hl : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro y
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    change ‖((y i:ℝ):ℂ)‖ ≤ ‖y‖
    rw [Complex.norm_real]
    exact norm_le_pi_norm y i
  let r := (R/2)/(4*Real.exp 1)
  have hr : 0 < r := by unfold r; positivity
  have hle : r ≤ R := (div_le_self (half_pos hR).le
    (by linarith [Real.add_one_le_exp 1] : 1 ≤ 4 * Real.exp 1)).trans (half_le_self hR.le)
  let f := fun x z => W (x,z)
  refine ⟨r, fun x => ((cTaylor (f x)).restrictScalars ℝ).compContinuousLinearMap L,hr,?_⟩
  intro x hx
  have hx' := ball_subset_ball hle hx
  have sub : closedBall (0:Fin p → ℂ) (R/2) ⊆ ball 0 R :=
    closedBall_subset_ball (half_lt_self hR)
  have hol : DifferentiableOn ℂ (f x) (ball 0 R) := wh x hx'
  obtain ⟨M,hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
    (hol.continuousOn.mono sub)
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self (half_pos hR).le))
  have hg := cTaylor_series (half_pos hR) hm
    ((complex_contDiff hol).mono (ball_subset_ball (half_le_self hR.le)))
    (fun z hz => hM z (ball_subset_closedBall hz))
  apply (chart_series hl (hg.restrictScalars (𝕜:=ℝ))).congr
  intro y hy
  rw [EMetric.mem_ball, edist_lt_ofReal] at hy
  exact wreal x hx' y (ball_subset_ball hle hy)

end
end OnePatch.Midpoint
