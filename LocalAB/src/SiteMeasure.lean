import FromSpray

/-! Compare the product of the frequency and spatial measures with the
fixed Haar measure of a five-block coordinate cell. The scalar depends
only on those measures. -/
namespace OnePatch.Physical.Geometry.Contour
open Recenter Boxes MeasureTheory Set Metric
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def siteEquiv (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (ℝ × ((ℝ × ℝ × V) × V)) ≃ₗ[ℝ] Coord V where
  toFun p := (p.2.1.1,p.2.1.2.1,p.2.1.2.2,p.2.2,p.1)
  invFun w := (w.2.2.2.2, (w.1,w.2.1,w.2.2.1),w.2.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem site_preimage (c : ℝ) :
    siteEquiv V ⁻¹' Q V c = Ioo (1-c) (1+c) ×ˢ ball (0 : (ℝ × ℝ × V) × V) c := by
  ext p
  rw [mem_preimage,mem_Q,mem_prod,mem_Ioo,mem_ball,dist_zero_right]
  have h : |p.1 - 1| < c ↔ 1-c < p.1 ∧ p.1 < 1+c := by
    rw [abs_lt]
    constructor <;> intro h <;> constructor <;> linarith only [h]
  change (|p.2.1.1| < c ∧ |p.2.1.2.1| < c ∧ ‖p.2.1.2.2‖ < c ∧
    ‖p.2.2‖ < c ∧ |p.1-1| < c) ↔ _
  simp only [h,Prod.norm_def,max_lt_iff,Real.norm_eq_abs]
  tauto

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem site_measure (μ : Measure (Coord V)) [μ.IsAddHaarMeasure]
    (m : Measure ((ℝ × ℝ × V) × V)) [m.IsAddHaarMeasure] :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ c : ℝ, 0 < c → ∀ f : Coord V → ℝ, ContinuousOn f (closedQ V c) →
      (∫ z in Ioo (1-c) (1+c), ∫ x in ball (0 : (ℝ × ℝ × V) × V) c,
        f (x.1.1,x.1.2.1,x.1.2.2,x.2,z) ∂m) = D * ∫ w in Q V c, f w ∂μ := by
  let ρ := (volume : Measure ℝ).prod m
  haveI : ρ.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let e := (siteEquiv V).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  haveI : (ρ.map e).IsAddHaarMeasure := (siteEquiv V).toContinuousLinearEquiv.isAddHaarMeasure_map ρ
  let D := Measure.addHaarScalarFactor (ρ.map e) μ
  have he : ρ.map e = D • μ := Measure.isAddLeftInvariant_eq_smul _ _
  refine ⟨D,D.property,?_⟩
  intro c _ f hf
  have hq : e ⁻¹' (Q V c) = Ioo (1-c) (1+c) ×ˢ ball (0 : (ℝ × ℝ × V) × V) c :=
    site_preimage c
  have hi : IntegrableOn f (Q V c) (ρ.map e) :=
    (hf.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hp := e.measurableEmbedding.integrableOn_map_iff.mp hi
  rw [hq] at hp
  change (∫ z in Ioo (1-c) (1+c), ∫ x in ball (0 : (ℝ × ℝ × V) × V) c, (f ∘ e) (z,x) ∂m) = _
  rw [← setIntegral_prod (f ∘ e) hp,← hq]
  change (∫ p in e ⁻¹' Q V c, f (e p) ∂ρ) = _
  rw [← setIntegral_map_equiv,he,Measure.restrict_smul,integral_smul_nnreal_measure]
  rfl

end
end OnePatch.Physical.Geometry.Contour

