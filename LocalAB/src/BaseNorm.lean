import CircleData
import CellEventual

/-! Integrate the modulus of the contour transform before testing its
frequency growth. This also controls absolute convergence of subsequent
base-frequency pairings. Only finiteness of the measure on O is needed. -/
namespace OnePatch.Physical.Geometry
open MeasureTheory Set Filter
open scoped BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {O : Set E} {ν : Measure ℝ} {T : ℝ} (m : Measure E)

def baseNorm (O : Set E) (d : Gaussian.Data (E →ᵇ ℂ) ν T) (η : ℝ) :=
  ∫ x in O, ‖d.K η x‖ ∂m

variable (d : Gaussian.Data (E →ᵇ ℂ) ν T)

theorem baseNorm_int (ho : m O < ⊤) (η : ℝ) :
    Integrable (fun x => ‖d.K η x‖) (m.restrict O) := by
  have h : IntegrableOn (fun _ => ‖d.K η‖) O m := integrableOn_const.mpr (Or.inr ho)
  apply Integrable.mono' h (d.K η).continuous.norm.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [norm_norm]
    exact (d.K η).norm_coe_le_norm x

theorem baseNorm_sq_int (ho : m O < ⊤) (η : ℝ) :
    Integrable (fun x => ‖d.K η x‖^2) (m.restrict O) := by
  have h : IntegrableOn (fun _ => ‖d.K η‖^2) O m := integrableOn_const.mpr (Or.inr ho)
  apply Integrable.mono' h ((d.K η).continuous.norm.pow 2).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((d.K η).norm_coe_le_norm x) _

theorem baseNorm_cont (ht : 0 < T) (ho : m O < ⊤) : Continuous (baseNorm m O d) := by
  have h := Dyadic.contour_continuous d ht
  rw [continuous_iff_continuousAt]
  intro η
  have hb : IntegrableOn (fun _ => ‖d.K η‖ + 1) O m :=
    integrableOn_const.mpr (Or.inr ho)
  unfold baseNorm
  apply continuousAt_of_dominated _ _ hb
  · exact Eventually.of_forall fun x =>
      (((BoundedContinuousFunction.evalCLM ℂ x).continuous.comp h).norm).continuousAt
  · exact Eventually.of_forall fun ξ => (baseNorm_int m d ho ξ).aestronglyMeasurable
  · filter_upwards [h.norm.continuousAt.eventually
      (gt_mem_nhds (show ‖d.K η‖ < ‖d.K η‖ + 1 by linarith))] with ξ hξ
    exact Eventually.of_forall fun x => by
      rw [norm_norm]
      exact ((d.K ξ).norm_coe_le_norm x).trans hξ.le

theorem baseNorm_sq (ho : m O < ⊤) (η : ℝ) :
    (baseNorm m O d η)^2 ≤ m.real O * ∫ x in O, ‖d.K η x‖^2 ∂m := by
  by_cases hz : m O = 0
  · simp only [baseNorm,Measure.restrict_eq_zero.mpr hz,integral_zero_measure,mul_zero,
      sq,zero_mul,le_refl]
  have hm : 0 < m.real O :=
    lt_of_le_of_ne measureReal_nonneg ((measureReal_ne_zero_iff ho.ne).mpr hz).symm
  let u := baseNorm m O d η
  let v := m.real O
  have hf := baseNorm_int m d ho η
  have hg := baseNorm_sq_int m d ho η
  have hk : IntegrableOn (fun _ => u^2) O m := integrableOn_const.mpr (Or.inr ho)
  have hn : 0 ≤ ∫ x in O, v^2 * ‖d.K η x‖^2 - (2*v*u) * ‖d.K η x‖ + u^2 ∂m := by
    apply integral_nonneg
    intro x
    change 0 ≤ v^2 * ‖d.K η x‖^2 - (2*v*u) * ‖d.K η x‖ + u^2
    exact (sq_nonneg (v * ‖d.K η x‖ - u)).trans_eq (by ring)
  rw [integral_add ((hg.const_mul _).sub' (hf.const_mul _)) hk,
    integral_sub (hg.const_mul _) (hf.const_mul _),integral_const_mul,integral_const_mul,
    setIntegral_const,smul_eq_mul] at hn
  change 0 ≤ v^2 * _ - (2*v*u) * u + v * u^2 at hn
  change u^2 ≤ v * _
  apply le_of_mul_le_mul_left _ (show 0 < v from hm)
  linarith only [hn]

omit [OpensMeasurableSpace E] in
theorem baseNorm_even (he : ∀ η x, ‖d.K (-η) x‖ = ‖d.K η x‖) (η : ℝ) :
    ‖baseNorm m O d (-η)‖ = ‖baseNorm m O d η‖ := by
  unfold baseNorm
  simp_rw [he]

end
end OnePatch.Physical.Geometry
