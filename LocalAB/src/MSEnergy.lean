import MSBase
import Mathlib.MeasureTheory.Integral.Prod

/-! Fubini for the continuous representatives of the angular slices. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  [Measure.IsAddHaarMeasure (volume : Measure (ℝ × E))]

theorem baseSlice_energy (v : Test E) {p : ℕ} (e : (Fin p → ℝ) → E)
    (he : MeasurePreserving e volume volume) :
    Integrable (fun η => ‖baseSlice v (e η)‖^2) ∧
    (∫ η, ‖baseSlice v (e η)‖^2) = ‖v‖^2 := by
  haveI : SFinite (volume : Measure E) := by
    rw [← he.map_eq]
    infer_instance
  let f := fun z : Phase E => ‖rep v z‖^2
  let a : ((ℝ × E) × E) ≃ᵐ Phase E := MeasurableEquiv.prodAssoc
  have ha : MeasurePreserving a volume volume := volume_preserving_prodAssoc
  have h : Integrable (f ∘ a) (volume.prod volume) :=
    (ha.integrable_comp_emb a.measurableEmbedding).mpr (norm_integrable v)
  let g := fun η : E => ∫ y : ℝ × E, f (y.1,y.2,η)
  have hg : Integrable g := h.integral_prod_right
  simp_rw [baseSlice_norm_sq]
  refine ⟨(he.integrable_comp hg.aestronglyMeasurable).mpr hg,?_⟩
  have hm : AEStronglyMeasurable g (volume.map e) := by
    rw [he.map_eq]
    exact hg.aestronglyMeasurable
  calc
    _ = ∫ η, g η ∂(volume.map e) := (integral_map he.measurable.aemeasurable hm).symm
    _ = ∫ η, g η := by rw [he.map_eq]
    _ = ∫ y, (f ∘ a) y ∂(volume.prod volume) := (integral_prod_symm _ h).symm
    _ = ∫ z, f z := ha.integral_comp' f
    _ = _ := (norm_squared v).symm

end
end OnePatch.Angular.Calculus.Realization
