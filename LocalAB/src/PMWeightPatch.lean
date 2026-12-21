import PMWeightPhase
import PMPreserve
import MRPatch

/-! Existence of the two physical weights without any operator hypotheses.
The two phases can vary with the full setting. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 7000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*}

theorem CompactPhase.preserves {a : ℝ × E → E → ℝ} (ha : CompactPhase a) :
    PreservesPhysical a := by
  obtain ⟨r,hr,h⟩ := ha.collar
  exact preserves_collar ha.temperate hr h

theorem exists_scalar_action {a : Setting Ψ → ℝ × E → E → ℝ}
    (ha : ∀ w, CompactPhase (a w)) :
    ∃ Q : Family E Ψ, ∀ w, ScalarAction w Q (a w) :=
  scalar_family (fun w => (ha w).preserves)

theorem exists_phase_weight {p : Setting Ψ → ℝ × E → E → ℝ}
    (hp : ∀ w, CompactPhase (p w)) :
    ∃ U : (Family E Ψ)ˣ, ∀ w, Multiplies w U (p w) := by
  apply exponential_unit
  · intro w
    exact ((hp w).comp (f := fun t => exp (w.N*t))
      (contDiff_const.mul contDiff_id).exp).preserves
  intro w
  exact ((hp w).comp (f := fun t => exp (-(w.N*t)))
    (contDiff_const.mul contDiff_id).neg.exp).preserves

theorem exists_patch_weights {p j : Setting Ψ → ℝ × E → E → ℝ}
    (hp : ∀ w, CompactPhase (p w)) (hj : ∀ w, CompactPhase (j w)) :
    ∃ (U J : (Family E Ψ)ˣ) (W : PatchWeights E U J),
      W.p = p ∧ W.j = j ∧ W.g = (fun w y q => slopeGradient (p w) y q) ∧
      W.k = (fun w y q => slopeGradient (j w) y q) := by
  obtain ⟨U,hU⟩ := exists_phase_weight hp
  obtain ⟨J,hJ⟩ := exists_phase_weight hj
  exact ⟨U,J,⟨p,j,fun w => slopeGradient (p w),fun w => slopeGradient (j w),
    hU,hJ,fun w => (hp w).hasDeriv,fun w => (hj w).hasDeriv⟩,rfl,rfl,rfl,rfl⟩

end
end OnePatch.Angular.Calculus.Realization
