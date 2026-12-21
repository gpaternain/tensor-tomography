import MPXExtend
import MPXNorm

/-! A single bounded operator on the base L² space performs synthesis
in the spatial variable on every representative satisfying the slice hypotheses. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Set OnePatch.Packets OnePatch.Angular.Calculus.Realization
open scoped InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def SynthRelation (v w : BaseHilbert E) : Prop :=
  ∃ F : ℝ × E → ℂ, SliceData F ∧ (v =ᵐ[volume] F) ∧ (w =ᵐ[volume] partialSynth F)

theorem synth_zero : SynthRelation (0 : BaseHilbert E) 0 := by
  have he : partialSynth (0 : ℝ × E → ℂ) = 0 := by
    ext y
    simp [partialSynth,synthesis]
  refine ⟨0,⟨continuous_zero,fun _ => integrable_zero _ _ _,?_⟩,Lp.coeFn_zero _ _ _,?_⟩
  · intro t
    change Integrable (fun x => partialSynth (0 : ℝ × E → ℂ) (t,x))
    simp [he]
  rw [he]
  exact Lp.coeFn_zero _ _ _

theorem synth_add {v w v' w' : BaseHilbert E}
    (h : SynthRelation v w) (h' : SynthRelation v' w') :
    SynthRelation (v+v') (w+w') := by
  obtain ⟨F,hF,hv,hw⟩ := h
  obtain ⟨G,hG,hv',hw'⟩ := h'
  refine ⟨F+G,hF.add hG,?_ ,?_⟩
  · filter_upwards [Lp.coeFn_add v v',hv,hv'] with y ha h1 h2
    rw [ha,Pi.add_apply,h1,h2,Pi.add_apply]
  filter_upwards [Lp.coeFn_add w w',hw,hw'] with y ha h1 h2
  rw [ha,Pi.add_apply,h1,h2,partialSynth_add hF hG]

theorem synth_smul (a : ℂ) {v w : BaseHilbert E} (h : SynthRelation v w) :
    SynthRelation (a • v) (a • w) := by
  obtain ⟨F,hF,hv,hw⟩ := h
  refine ⟨a • F,hF.smul a,?_,?_⟩
  · filter_upwards [Lp.coeFn_smul a v,hv] with y ha h1
    rw [ha,Pi.smul_apply,h1,Pi.smul_apply]
  filter_upwards [Lp.coeFn_smul a w,hw] with y ha h1
  rw [ha,Pi.smul_apply,h1,partialSynth_smul,smul_eq_mul]

theorem exists_partial_synthesis (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ P : Lp ℂ 2 (volume : Measure (ℝ × E)) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × E)),
      ∀ (v : Lp ℂ 2 (volume : Measure (ℝ × E))) (F : ℝ × E → ℂ), Continuous F →
        (∀ t, Integrable (fun ξ => F (t,ξ))) →
        (∀ t, Integrable (synthesis (fun ξ => F (t,ξ)))) → (v =ᵐ[volume] F) →
        (P v) =ᵐ[volume] (fun y => synthesis (fun ξ => F (y.1,ξ)) y.2) := by
  obtain ⟨P,hP⟩ := extend_relation (SynthRelation (E := E)) synth_zero
    (@synth_add E _ _ _ _ _) (@synth_smul E _ _ _ _ _)
    (Real.sqrt (jac (Module.finrank ℝ E)))
    (by rintro v w ⟨F,hF,hv,hw⟩; exact hF.output_bound hv hw)
  refine ⟨P,?_⟩
  intro v F hc hi hs hv
  have hF : SliceData F := ⟨hc,hi,hs⟩
  have hm := hF.output hv
  have he : P v = hm.toLp _ := hP ⟨F,hF,hv,hm.coeFn_toLp⟩
  rw [he]
  exact hm.coeFn_toLp

end
end OnePatch.Midpoint
