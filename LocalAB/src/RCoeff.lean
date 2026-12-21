import RPolynomial
import RRelations

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*}

inductive Derivative : ℕ → Family E Ψ → Prop where
  | slope (i : Index E) : Derivative 0 (dirs etaProj i)
  | base (i : Index E) : Derivative 1 (dirs xiProj i)

/-- The only primitive estimates in this structure are for coefficients.
The rules for the derivatives and the rational multipliers are theorems. -/
structure Coefficients (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] (Ψ : ℝ → Type*) where
  has : ℤ → ℕ → Family E Ψ → Prop
  size : ∀ {d s a}, has d s a → Bound (scale E Ψ) (cGrade d s) a
  commute : ∀ {d s e u a b}, has d s a → has e u b → a*b = b*a
  self : ∀ {d s a}, has d s a → star a = a
  partials : ∀ {d s a r x}, Derivative r x → has d s a → has d s (bracket x a)
  move : ∀ {d s a}, has d s a → has d s (bracket a (transport E Ψ))
  time : has 0 0 (clockOp E Ψ)
  factor : has 0 0 (expOp E Ψ)
  half : has 0 0 (constantFamily (fun _ => 1/2))
  scaleSq : has 2 0 (constantFamily (fun w => s w ^ 2))
  kappa : has 2 0 (constantFamily gap)

namespace Coefficients
variable (C : Coefficients E Ψ)

def differential : Differential (scale E Ψ) (transport E Ψ) where
  coeff := C.has
  deriv := Derivative
  sizeC := C.size
  sizeD := by
    intro r x h
    cases h with
    | slope i => exact q_bound i
    | base i => exact x_bound i
  cc := C.commute
  dd := by
    intro r t x y h g
    cases h <;> cases g <;> exact freq_commute _ _
  dc := C.partials
  yc := C.move
  yd := by
    intro r x h
    cases h with
    | slope i => rw [q_bracket]; exact x_bound i
    | base i => rw [x_bracket]; exact Bound.zero _ _

abbrev letters := C.differential.letters

theorem adjoints : StarLetters C.letters := by
  apply C.differential.adjoints
  · intro d t a h
    rw [C.self h]
    exact h
  · intro r x h
    change Derivative r x at h
    cases h <;> exact freqDir_skew _

theorem half_unit : Half C.letters (constantFamily (fun _ => 1/2)) where
  word := C.differential.coeffWord C.half
  twice := ((constant_acts _).add (constant_acts _)).ext
    (Acts.one.congr (by intro w z; norm_num))
  sym := C.self C.half
  scalar := (constant_acts _).central

end Coefficients

end
end OnePatch.Angular.Calculus.Realization
