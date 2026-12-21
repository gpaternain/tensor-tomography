import Boxes
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace OnePatch.Physical.Geometry
open Set MeasureTheory Metric
noncomputable section
set_option maxHeartbeats 1400000

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsAddHaarMeasure] (T : X ≃ₗ[ℝ] X) (p b : X)

def rechart : X ≃ᵐ X :=
  ((MeasurableEquiv.addRight (-p)).trans
    T.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv).trans (MeasurableEquiv.addLeft b)

theorem rechart_apply (x : X) : rechart T p b x = b + T (x-p) := by
  rw [sub_eq_add_neg]
  rfl

theorem rechart_map :
    μ.map (rechart T p b) = ENNReal.ofReal |LinearMap.det (T.symm : X →ₗ[ℝ] X)| • μ := by
  ext s hs
  rw [Measure.map_apply (rechart T p b).measurable hs, Measure.smul_apply]
  change μ ((fun x => x + -p) ⁻¹' (T ⁻¹' ((fun y => b + y) ⁻¹' s))) = _ * μ s
  rw [measure_preimage_add_right,μ.addHaar_preimage_linearEquiv,measure_preimage_add]

include μ in
theorem jacobian_le (ht : LipschitzWith 8 T.symm) :
    |LinearMap.det (T.symm : X →ₗ[ℝ] X)| ≤ 8^Module.finrank ℝ X := by
  haveI : ProperSpace X := FiniteDimensional.proper ℝ X
  have sub : T ⁻¹' ball 0 1 ⊆ ball 0 8 := by
    intro x hx
    have hx' : dist (T x) 0 < 1 := mem_ball.mp hx
    have he := ht.dist_le_mul (T x) 0
    rw [T.symm_apply_apply,map_zero] at he
    norm_num at he
    rw [mem_ball,dist_zero_right]
    rw [dist_zero_right] at hx'
    linarith only [he,hx']
  have le := measure_mono (μ := μ) sub
  rw [μ.addHaar_preimage_linearEquiv,μ.addHaar_ball_of_pos 0 (by norm_num : (0:ℝ) < 8)] at le
  have hf : μ (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hp := ENNReal.toReal_pos (measure_ball_pos μ 0 zero_lt_one).ne' hf
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) le
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal (by positivity)] at he
  exact le_of_mul_le_mul_right he hp

theorem affine_integral (ht : LipschitzWith 8 T.symm) {f g : X → ℝ} {s t : Set X}
    {K : ℝ} (hk : 0 ≤ K) (hs : MeasurableSet s)
    (hf : IntegrableOn f s μ) (hg : IntegrableOn g t μ)
    (hp : ∀ y, 0 ≤ g y) (hm : MapsTo (fun x => b + T (x-p)) s t)
    (hd : ∀ x ∈ s, f x ≤ K * g (b + T (x-p))) :
    (∫ x in s, f x ∂μ) ≤ K * (8^Module.finrank ℝ X * ∫ y in t, g y ∂μ) := by
  let e := rechart T p b
  have sub : s ⊆ e ⁻¹' t := by
    intro x hx
    change rechart T p b x ∈ t
    rw [rechart_apply]
    exact hm hx
  have hi : IntegrableOn (g ∘ e) (e ⁻¹' t) μ := by
    rw [← e.measurableEmbedding.integrableOn_map_iff,show e = rechart T p b from rfl,
      rechart_map, IntegrableOn,Measure.restrict_smul]
    exact Integrable.smul_measure hg ENNReal.ofReal_ne_top
  have hg' : 0 ≤ ∫ y in t, g y ∂μ := integral_nonneg hp
  calc
    _ ≤ ∫ x in s, K * (g ∘ e) x ∂μ := by
      apply setIntegral_mono_on hf ((hi.mono_set sub).const_mul K) hs
      intro x hx
      simpa only [Function.comp_apply,e,rechart_apply] using hd x hx
    _ = K * ∫ x in s, (g ∘ e) x ∂μ := integral_const_mul _ _
    _ ≤ K * ∫ x in e ⁻¹' t, g (e x) ∂μ :=
      mul_le_mul_of_nonneg_left (setIntegral_mono_set hi
        (Filter.Eventually.of_forall (fun x => hp (e x))) (Filter.Eventually.of_forall sub)) hk
    _ ≤ _ := by
      rw [← setIntegral_map_equiv,show e = rechart T p b from rfl,rechart_map,
        Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (jacobian_le μ T ht) hg') hk

end
end OnePatch.Physical.Geometry

