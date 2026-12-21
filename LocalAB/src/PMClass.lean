import PMWeightedTime
import PMJetBound
import PMTerms
import RGraph

/-! A concrete coefficient class. No assumptions about commutators or
weighted operator bounds enter its construction. -/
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


inductive PhysicalTerm : ℤ → ℕ → Family E Ψ → Prop where
  | time {d : ℕ} {P : Family E Ψ} : TimeTerm d P → PhysicalTerm d 0 P
  | small {P : Family E Ψ} : SmallTerm P → PhysicalTerm 0 1 P
  | shifted {P : Family E Ψ} : PhaseTerm P → PhysicalTerm 1 1 P

variable {b : ℤ} {j : ℕ}

theorem PhysicalTerm.scalar (h : PhysicalTerm b j P) :
    ∃ a : Setting Ψ → ℝ × E → E → ℝ, ∀ w, ScalarAction w P (a w) := by
  cases h with
  | @time d _ ht =>
    obtain ⟨f,_,e⟩ := ht
    exact ⟨fun w y _ => s w ^ d * f y.1,e⟩
  | small ht =>
    obtain ⟨f,_,e⟩ := ht
    exact ⟨fun w y q => w.radius * f w.radius (y,q),e⟩
  | shifted ht =>
    obtain ⟨f,_,e⟩ := ht
    exact ⟨fun w y q => w.N * f w.radius w.weight (y,q),e⟩

theorem PhysicalTerm.vertical (h : PhysicalTerm b j P) :
    Vertical (scale E Ψ) b j P := by
  cases h with
  | time ht => exact ht.vertical
  | small ht =>
    obtain ⟨f,hf,e⟩ := ht
    exact hf.vertical e
  | shifted ht => exact ht.vertical

variable (E Ψ) in
def physicalClass : ScalarClass E Ψ where
  has := PhysicalTerm
  vert h := h.vertical
  commute := by
    intro _ _ _ _ _ _ h k
    obtain ⟨a,ha⟩ := h.scalar
    obtain ⟨b,hb⟩ := k.scalar
    exact ScalarAction.commute ha hb
  self := by
    intro _ _ _ h
    obtain ⟨a,ha⟩ := h.scalar
    exact ScalarAction.symmetric ha
  partials := by
    intro _ _ _ _ _ hd h
    cases h with
    | time ht => exact .time (ht.partial hd)
    | small ht => exact .small (ht.partial hd)
    | shifted ht => exact .shifted (ht.partial hd)
  move := by
    intro _ _ _ h
    cases h with
    | time ht => exact .time ht.move
    | small ht => exact .small ht.move
    | shifted ht => exact .shifted ht.move
  time := .time TimeTerm.clock
  factor := .time TimeTerm.factor
  half := .time TimeTerm.half
  scaleSq := .time TimeTerm.square
  kappa := .time TimeTerm.kappa

variable (E Ψ) in
def physicalCoefficients : Coefficients E Ψ := (physicalClass E Ψ).toCoefficients

theorem SmallTerm.coeff (h : SmallTerm P) : (physicalCoefficients E Ψ).has 0 1 P :=
  PhysicalTerm.small h

theorem PhaseTerm.coeff (h : PhaseTerm P) : (physicalCoefficients E Ψ).has 1 1 P :=
  PhysicalTerm.shifted h

end
end OnePatch.Angular.Calculus.Realization
