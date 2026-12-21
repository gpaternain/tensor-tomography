import MBReal

/-! Continuity and local integrability of the real trace from the L¹ hypothesis. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Set Metric OnePatch.Physical.Geometry.Contour
noncomputable section
set_option maxHeartbeats 1200000

variable {p : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {f : (Fin p → ℝ) → H}

theorem band_trace_continuous (hf : Integrable f) :
    Continuous (fun x => bandIntegral f (realAngles x)) := by
  unfold bandIntegral
  apply continuous_of_dominated (bound := fun η => ‖f η‖) _ _ hf.norm
  · filter_upwards with η
    simp only [bandPhase_real]
    fun_prop
  · exact fun x => band_measurable hf (realAngles x)
  · intro x
    filter_upwards with η
    simp only [norm_smul,band_real_unit,one_mul,le_refl]

theorem band_trace_integrableOn (hf : Integrable f) (r : ℝ) :
    IntegrableOn (fun x => ‖bandIntegral f (realAngles x)‖^2) (ball 0 r) :=
  (((band_trace_continuous hf).norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall (0 : Fin p → ℝ) r)).mono_set ball_subset_closedBall

end
end OnePatch.Midpoint
