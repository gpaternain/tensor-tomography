import AngleContour
/-! Periodicizing a Banach-valued holomorphic slope germ.
The strip bound is inherited from a ball by the elementary sine estimate. -/

namespace OnePatch.Physical.Geometry.Contour
open Filter Set
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

open Real MeasureTheory Metric
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  {m p : ℕ} {ρ C r R : ℝ} {μ : Measure (Fin p → ℝ)}

def sineAngles (r : ℝ) (z : Fin p → ℂ) : Fin p → ℂ :=
  fun i => r * Complex.sin (z i)

theorem sineAngles_bound (hr : 0 < r) {z : Fin p → ℂ} (hz : ∀ i, |(z i).im| ≤ ρ) :
    ‖sineAngles r z‖ ≤ r * Real.exp ρ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  unfold sineAngles
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
  apply mul_le_mul_of_nonneg_left _ hr.le
  rw [Complex.sin,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  apply le_trans (norm_sub_le _ _)
  rw [Complex.norm_exp,Complex.norm_exp,mul_two]
  apply add_le_add
  · rw [Real.exp_le_exp]
    simpa [Complex.mul_re] using (abs_le.mp (hz i)).2
  rw [Real.exp_le_exp]
  simpa [Complex.mul_re] using neg_le.mp (abs_le.mp (hz i)).1

omit [CompleteSpace W] in
theorem periodic_slope_average (hr : 0 < r) (hρ : 0 < ρ) (hR : r * Real.exp ρ < R)
    {w : (Fin p → ℂ) → W} (hd : DifferentiableOn ℂ w (ball 0 R)) (hc : 0 ≤ C)
    (hb : ∀ z ∈ ball 0 R, ‖w z‖ ≤ C)
    (ha : ∀ (k : Frequencies p) (t : ℝ),
      (∫ x, angularIntegrand (w ∘ sineAngles r) k (realShift k t x) ∂μ) =
        angularCoefficient μ (w ∘ sineAngles r) k) :
    AngularAverage μ (w ∘ sineAngles r) ρ C := by
  have hm (z : Fin p → ℂ) (hz : ∀ i, |(z i).im| ≤ ρ) : sineAngles r z ∈ ball 0 R := by
    rw [mem_ball,dist_zero_right]
    exact (sineAngles_bound hr hz).trans_lt hR
  refine ⟨hρ,hc,?_,fun z hz => hb _ (hm z hz),?_,ha⟩
  · intro z hz
    exact (hd.differentiableAt (isOpen_ball.mem_nhds (hm z hz))).comp z
      (show DifferentiableAt ℂ (sineAngles r) z by unfold sineAngles; fun_prop)
  intro z j
  simp only [Function.comp_apply]
  congr 1
  funext i
  simp [sineAngles,Complex.sin_add_int_mul_two_pi]

theorem analytic_control_ball {w : (Fin p → ℂ) → W} (hw : AnalyticAt ℂ w 0) (ρ : ℝ) :
    ∃ r R C : ℝ, 0 < r ∧ r * Real.exp ρ < R ∧ DifferentiableOn ℂ w (ball 0 R) ∧
      0 ≤ C ∧ ∀ z ∈ ball 0 R, ‖w z‖ ≤ C := by
  have h : ∀ᶠ z in 𝓝 (0 : Fin p → ℂ), ‖w z‖ < ‖w 0‖ + 1 :=
    hw.continuousAt.norm.eventually (gt_mem_nhds (by linarith))
  obtain ⟨R,hR,hh⟩ := Metric.mem_nhds_iff.mp (hw.eventually_analyticAt.and h)
  refine ⟨R/2 / Real.exp ρ,R,‖w 0‖ + 1,by positivity,?_,
    fun _ hz => (hh hz).1.differentiableAt.differentiableWithinAt,
    by positivity,fun _ hz => (hh hz).2.le⟩
  rw [div_mul_cancel₀ _ (Real.exp_pos _).ne']
  linarith

end
end OnePatch.Physical.Geometry.Contour
