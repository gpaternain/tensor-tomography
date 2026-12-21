import BaseNorm
import SliceBound

namespace OnePatch.Physical.Geometry
open MeasureTheory Filter Set Topology Gaussian
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {O : Set E} (m : Measure E) [m.IsAddHaarMeasure] {T : ℝ}
    {ν : Measure ℝ} [SFinite ν] (d : Gaussian.Data (E →ᵇ ℂ) ν T)
    {k : ℕ} {f : E × ℝ → ℂ}

def onTest (d : Gaussian.Data (E →ᵇ ℂ) ν T) (f : E × ℝ → ℂ) (p : E × ℝ) :=
  Gaussian.test (fun t => f (p.1,t)) p.2 * d.K p.2 p.1

def inverseTest (m : Measure E) (O : Set E) (d : Gaussian.Data (E →ᵇ ℂ) ν T)
    (f : E × ℝ → ℂ) := ∫ x in O, (∫ η, onTest d f (x,η)) ∂m

omit [SFinite ν] in
theorem tested_int (ht : 0 < T) (ho : m O < ⊤)
    (hw : Integrable (fun η => (Dyadic.weight k η * ‖baseNorm m O d η‖)^2))
    (hf : Transport.Test (O ×ˢ univ) f) :
    Integrable (onTest d f) ((m.restrict O).prod volume) := by
  obtain ⟨C,hC,u⟩ := slice_decay k hf
  have hd : Continuous (fun p : E × ℝ => d.K p.2 p.1) :=
    BoundedContinuousFunction.continuous_eval.comp
      (((Dyadic.contour_continuous d ht).comp continuous_snd).prodMk continuous_fst)
  have hs : StronglyMeasurable (onTest d f) := (slice_meas hf).mul hd.stronglyMeasurable
  let r := fun η => C * Dyadic.weight k η / (1+|η|)
  have hi (η : ℝ) := (baseNorm_int m d ho η).const_mul (r η)
  have hp (η) (x : E) : ‖onTest d f (x,η)‖ ≤ r η * ‖d.K η x‖ := by
    rw [onTest,norm_mul]
    exact mul_le_mul_of_nonneg_right (u x η) (norm_nonneg _)
  apply (integrable_prod_iff' hs.aestronglyMeasurable).mpr
  constructor
  · exact Eventually.of_forall (fun η => (hi η).mono'
      (hs.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall (hp η)))
  · apply (hw.add (integrable_inv_one_add_sq.const_mul (C^2))).mono'
      (hs.norm.integral_prod_left'.aestronglyMeasurable)
    refine Eventually.of_forall fun η => ?_
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    have hle := norm_integral_le_of_norm_le (f := fun x => ‖onTest d f (x,η)‖) (hi η)
      (Eventually.of_forall (fun x => by rw [norm_norm]; exact hp η x))
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),integral_const_mul] at hle
    apply hle.trans
    change r η * baseNorm m O d η ≤ (Dyadic.weight k η * ‖baseNorm m O d η‖)^2 + C^2 * (1+η^2)⁻¹
    rw [Real.norm_eq_abs, mul_pow,sq_abs,← mul_pow]
    have h₁ : (C/(1+|η|))^2 ≤ C^2 * (1+η^2)⁻¹ := by
      rw [div_pow,← div_eq_mul_inv]
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      rw [add_sq,sq_abs]
      linarith only [abs_nonneg η]
    have he : r η * baseNorm m O d η = C/(1+|η|)*(Dyadic.weight k η * baseNorm m O d η) := by
      unfold r
      ring
    rw [he]
    nlinarith only [h₁, sq_nonneg (C/(1+|η|) - Dyadic.weight k η * baseNorm m O d η),
      sq_nonneg (C/(1+|η|)),sq_nonneg (Dyadic.weight k η * baseNorm m O d η)]

end
end OnePatch.Physical.Geometry

