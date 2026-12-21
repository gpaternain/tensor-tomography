import PMScaled
import PMJet
import PMVerticalCount

/-! The two small coefficients. The unshifted family is smooth also
in the scale. The weight may be chosen independently at each scale. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6200
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] {Ψ : ℝ → Type*}
variable {P Q : Family E Ψ} {U : (Family E Ψ)ˣ} {w : Setting Ψ}


def SmallTerm (P : Family E Ψ) : Prop :=
  ∃ a : ℝ → (ℝ × E) × E → ℝ, JetFamily a ∧
    ∀ w, ScalarAction w P (fun y q => w.radius * a w.radius (y,q))

def PhaseTerm (P : Family E Ψ) : Prop :=
  ∃ a : ∀ ε, Ψ ε → (ℝ × E) × E → ℝ, (∀ ε ψ, JetCompact (a ε ψ)) ∧
    ∀ w, ScalarAction w P (fun y q => w.N * a w.radius w.weight (y,q))

theorem SmallTerm.partial {r : ℕ} {X : Family E Ψ}
    (h : SmallTerm P) (hd : Derivative r X) : SmallTerm (bracket X P) := by
  obtain ⟨a,ha,hP⟩ := h
  cases hd with
  | slope i => exact ⟨_,ha.dq (stdOrthonormalBasis ℝ E i),
      fun w => (hP w).scaled_q (ha.at_scale w.radius).smooth i⟩
  | base i => exact ⟨_,ha.dx (stdOrthonormalBasis ℝ E i),
      fun w => (hP w).scaled_x (ha.at_scale w.radius).smooth i⟩

theorem SmallTerm.move (h : SmallTerm P) : SmallTerm (bracket P (transport E Ψ)) := by
  obtain ⟨a,ha,hP⟩ := h
  exact ⟨_,ha.flow,fun w => (hP w).scaled_move (ha.at_scale w.radius).smooth⟩

theorem PhaseTerm.partial {r : ℕ} {X : Family E Ψ}
    (h : PhaseTerm P) (hd : Derivative r X) : PhaseTerm (bracket X P) := by
  obtain ⟨a,ha,hP⟩ := h
  cases hd with
  | slope i => exact ⟨_,fun ε ψ => (ha ε ψ).dq (stdOrthonormalBasis ℝ E i),
      fun w => (hP w).scaled_q (ha w.radius w.weight).smooth i⟩
  | base i => exact ⟨_,fun ε ψ => (ha ε ψ).dx (stdOrthonormalBasis ℝ E i),
      fun w => (hP w).scaled_x (ha w.radius w.weight).smooth i⟩

theorem PhaseTerm.move (h : PhaseTerm P) : PhaseTerm (bracket P (transport E Ψ)) := by
  obtain ⟨a,ha,hP⟩ := h
  exact ⟨_,fun ε ψ => (ha ε ψ).flow,fun w => (hP w).scaled_move (ha w.radius w.weight).smooth⟩

theorem PhaseTerm.vertical (h : PhaseTerm P) : Vertical (scale E Ψ) 1 1 P := by
  obtain ⟨a,ha,hP⟩ := h
  exact ScalarAction.vertical_count_free (a := a) hP
    (fun ε ψ => (ha ε ψ).smooth) (fun ε ψ => (ha ε ψ).compact)

end
end OnePatch.Angular.Calculus.Realization
