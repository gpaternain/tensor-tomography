import MBIntegral

/-! Differentiation of the vector-valued integral with compact spectral support. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Set
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000

variable {p : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {f : (Fin p → ℝ) → H} {R : ℝ}

/-- Derivative of the spectral integrand with respect to its complex argument. -/
def bandDeriv (f : (Fin p → ℝ) → H) (z : Fin p → ℂ) (η : Fin p → ℝ) :
    (Fin p → ℂ) →L[ℂ] H :=
  (Complex.exp (bandPhase η z) • bandPhase η).smulRight (f η)

theorem bandDeriv_measurable (hf : Integrable f) (z : Fin p → ℂ) :
    AEStronglyMeasurable (bandDeriv f z) volume := by
  have hc : Continuous (fun η : Fin p → ℝ => Complex.exp (bandPhase η z) • bandPhase η) :=
    (Complex.continuous_exp.comp
      (bandPhase_cont.clm_apply (continuous_const (y := z)))).smul bandPhase_cont
  have hd : Continuous (fun v : ((Fin p → ℂ) →L[ℂ] ℂ) × H =>
      ContinuousLinearMap.smulRightL ℂ (Fin p → ℂ) H v.1 v.2) :=
    ((ContinuousLinearMap.smulRightL ℂ (Fin p → ℂ) H).continuous.comp
      continuous_fst).clm_apply continuous_snd
  exact hd.comp_aestronglyMeasurable
    (hc.aestronglyMeasurable.prodMk hf.aestronglyMeasurable)

theorem bandDeriv_bound (_hR : 0 ≤ R) (hs : ∀ η, R < ‖η‖ → f η = 0)
    {r : ℝ} {z : Fin p → ℂ} (hz : ‖z‖ ≤ r) (η : Fin p → ℝ) :
    ‖bandDeriv f z η‖ ≤ Real.exp ((p : ℝ) * R * r) * ((p : ℝ) * R) * ‖f η‖ := by
  rw [bandDeriv, ContinuousLinearMap.norm_smulRight_apply]
  by_cases hη : ‖η‖ ≤ R
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (norm_smul_le (Complex.exp (bandPhase η z)) (bandPhase η)).trans
    exact mul_le_mul (bandPhase_growth hη hz) ((bandPhase_norm η).trans
      (mul_le_mul_of_nonneg_left hη (by positivity))) (norm_nonneg _) (by positivity)
  · simp [hs η (lt_of_not_ge hη)]

theorem band_hasFDerivAt (hR : 0 ≤ R) (hf : Integrable f) (hs : ∀ η, R < ‖η‖ → f η = 0)
    (z : Fin p → ℂ) :
    HasFDerivAt (bandIntegral f) (∫ η, bandDeriv f z η) z := by
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun w η => Complex.exp (bandPhase η w) • f η) (F' := bandDeriv f)
    (bound := fun η => Real.exp ((p : ℝ) * R * (‖z‖ + 1)) * ((p : ℝ) * R) * ‖f η‖)
    zero_lt_one
  · exact Eventually.of_forall (band_measurable hf)
  · exact band_integrable hf hs z
  · exact bandDeriv_measurable hf z
  · refine Eventually.of_forall fun η w hw => bandDeriv_bound hR hs ?_ η
    rw [Metric.mem_ball, dist_eq_norm] at hw
    linarith [norm_sub_norm_le w z]
  · exact hf.norm.const_mul _
  · exact Eventually.of_forall fun η w _ =>
      (bandPhase η).hasFDerivAt.cexp.smul_const (f η)

/-- The negative-phase Fourier transform of an integrable density supported
in a bounded spectral ball is entire. -/
theorem band_differentiable (hR : 0 ≤ R) (hf : Integrable f)
    (hs : ∀ η, R < ‖η‖ → f η = 0) : Differentiable ℂ (bandIntegral f) :=
  fun z => (band_hasFDerivAt hR hf hs z).differentiableAt

end
end OnePatch.Midpoint
