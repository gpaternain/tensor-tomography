import MPHInv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Projection
namespace OnePatch.Midpoint
open MeasureTheory Filter Set OnePatch.Packets OnePatch.Angular.Calculus.Realization
open scoped InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]


def partialSynth (F : ℝ × E → ℂ) (y : ℝ × E) :=
  synthesis (fun ξ => F (y.1,ξ)) y.2

structure SliceData (F : ℝ × E → ℂ) : Prop where
  cont : Continuous F
  freq : ∀ t, Integrable (fun ξ => F (t,ξ))
  phys : ∀ t, Integrable (synthesis (fun ξ => F (t,ξ)))

variable {F G : ℝ × E → ℂ}

theorem synth_slice_int {f : E → ℂ} (hi : Integrable f) (x : E) :
    Integrable (fun ξ => phase (-ξ) x * f ξ) := by
  have hc : Continuous (fun ξ => phase (-ξ) x) := by unfold phase; fun_prop
  refine hi.norm.mono' (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (Eventually.of_forall fun ξ => ?_)
  simp [norm_mul,phase_norm]

theorem partialSynth_add (hF : SliceData F) (hG : SliceData G) (y : ℝ × E) :
    partialSynth (F+G) y = partialSynth F y + partialSynth G y := by
  simp only [partialSynth,synthesis,Pi.add_apply,mul_add]
  exact integral_add (synth_slice_int (hF.freq _) _) (synth_slice_int (hG.freq _) _)

theorem partialSynth_smul (F : ℝ × E → ℂ) (a : ℂ) (y : ℝ × E) :
    partialSynth (a • F) y = a * partialSynth F y :=
  synthesis_const a (fun ξ => F (y.1,ξ)) y.2

theorem SliceData.add (hF : SliceData F) (hG : SliceData G) : SliceData (F+G) := by
  refine ⟨hF.cont.add hG.cont,fun t => (hF.freq t).add (hG.freq t),?_⟩
  intro t
  exact ((hF.phys t).add (hG.phys t)).congr
    (Eventually.of_forall fun x => (partialSynth_add hF hG (t,x)).symm)

theorem SliceData.smul (a : ℂ) (hF : SliceData F) : SliceData (a • F) := by
  refine ⟨(continuous_const (y := a)).smul hF.cont,fun t => (hF.freq t).const_mul a,?_⟩
  intro t
  exact ((hF.phys t).const_mul a).congr
    (Eventually.of_forall fun x => (partialSynth_smul F a (t,x)).symm)

theorem SliceData.meas (hF : SliceData F) : StronglyMeasurable (partialSynth F) := by
  have hc : Continuous (Function.uncurry (fun (y : ℝ × E) (ξ : E) =>
      phase (-ξ) y.2 * F (y.1,ξ))) := by
    unfold Function.uncurry phase
    have hf := hF.cont
    fun_prop
  exact hc.stronglyMeasurable.integral_prod_right

theorem SliceData.integrable_sq (hF : SliceData F) (t : ℝ) :
    Integrable (fun x : E => ‖partialSynth F (t,x)‖^2) := by
  let f := fun ξ => F (t,ξ)
  let B := ∫ ξ, ‖f ξ‖
  have hb (x : E) : ‖partialSynth F (t,x)‖ ≤ B := by
    refine norm_integral_le_of_norm_le (hF.freq t).norm (Eventually.of_forall fun ξ => ?_)
    simp [norm_mul,phase_norm,f]
  have hm : AEStronglyMeasurable (fun x : E => ‖partialSynth F (t,x)‖^2) := by
    simp only [pow_two]
    exact (hF.phys t).aestronglyMeasurable.norm.mul (hF.phys t).aestronglyMeasurable.norm
  refine ((hF.phys t).norm.const_mul B).mono' hm (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),pow_two]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

theorem SliceData.parseval (hF : SliceData F) (t : ℝ) :
    (∫ x, ‖partialSynth F (t,x)‖^2) =
      jac (Module.finrank ℝ E) * ∫ ξ, ‖F (t,ξ)‖^2 := by
  let f := fun ξ => F (t,ξ)
  have ha : Integrable (analysis f) := by
    rw [show analysis f = fun x => synthesis f (-x) from funext fun x => (synthesis_neg f x).symm]
    exact (hF.phys t).comp_neg
  rw [← integral_neg_eq_self]
  simp only [partialSynth,synthesis_neg]
  exact analysis_sq (hF.cont.comp (continuous_const.prodMk continuous_id)) (hF.freq t) ha

end
end OnePatch.Midpoint
