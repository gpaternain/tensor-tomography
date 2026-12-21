import RGaussTest
import RGraph
import GraphFourier
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

open scoped FourierTransform
open OnePatch.Packets MeasureTheory.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*}

omit [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem transfer_density {f : (ℝ × E) × E → ℝ} {g : Phase E → ℝ}
    (hf : StronglyMeasurable f) (hf₀ : ∀ z, 0 ≤ f z)
    (hi : Integrable g) (hu : ∀ t η, Integrable (fun x => f ((t,x),η)))
    (he : ∀ t η, (∫ x, f ((t,x),η)) = ∫ x, g (t,x,η)) :
    Integrable f (volume.prod volume) ∧
    (∫ z, f z ∂volume.prod volume) = ∫ z, g z := by
  let a : (ℝ × E) × E ≃ᵐ Phase E := MeasurableEquiv.prodAssoc
  have hp : MeasurePreserving a (volume.prod volume) volume := volume_preserving_prodAssoc
  have h : Integrable f (volume.prod volume) := by
    apply (hp.symm a).integrable_comp_emb a.symm.measurableEmbedding |>.mp
    have hm := hf.comp_measurable a.symm.measurable
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    have hi' : Integrable g ((volume : Measure ℝ).prod (volume.prod volume)) := hi
    have hs : ∀ᵐ t : ℝ, Integrable (fun z : E × E => f ((t,z.1),z.2)) (volume.prod volume) := by
      filter_upwards [hi'.prod_right_ae] with t ht
      apply (integrable_prod_iff'
        (hm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr
      refine ⟨Eventually.of_forall (hu t), ?_⟩
      change Integrable (fun η => ∫ x, ‖f ((t,x),η)‖) _
      simp_rw [Real.norm_of_nonneg (hf₀ _),he]
      exact ht.integral_prod_right
    refine ⟨hs,hi'.integral_prod_left.congr ?_⟩
    filter_upwards [hi'.prod_right_ae,hs] with t ht hf'
    change (∫ z : E × E, g (t,z) ∂volume.prod volume) =
        (∫ z : E × E, ‖f ((t,z.1),z.2)‖ ∂volume.prod volume)
    simp_rw [Real.norm_of_nonneg (hf₀ _)]
    rw [integral_prod_symm _ ht,integral_prod_symm _ hf']
    simp_rw [he]
  refine ⟨h,?_⟩
  rw [regroup _ h,phase_slices _ hi]
  simp_rw [he]

end
end OnePatch.Angular.Calculus.Realization
