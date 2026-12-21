import RShift
import ScaleWeightGraph
import GraphDual
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*}

theorem horizontal_graph : Graph (scale E Ψ) (dirs xiProj) := by
  apply FourierData.graph_of_squares
  intro w v
  refine Eventually.of_forall fun z => ?_
  let b := stdOrthonormalBasis ℝ E
  change (‖z.2.1‖ * ‖rep v z‖)^2 =
    ∑ i : Index E, ‖rep (action w (freqDir (component i xiProj)) v) z‖^2
  rw [mul_pow,← b.sum_sq_norm_inner z.2.1,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [freqDir_apply,norm_smul,norm_mul,Complex.norm_I,one_mul,mul_pow]
  rfl

variable (E Ψ) in
def norming : Dual (scale E Ψ) :=
  (fourier E Ψ).dual _ _ _ _ _ approx (fun w => pairing_adj w)

structure ScalarClass (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] (Ψ : ℝ → Type*) where
  has : ℤ → ℕ → Family E Ψ → Prop
  vert : ∀ {d s a}, has d s a → Vertical (scale E Ψ) d s a
  commute : ∀ {d s e u a b}, has d s a → has e u b → a*b = b*a
  self : ∀ {d s a}, has d s a → star a = a
  partials : ∀ {d s a r x}, Derivative r x → has d s a → has d s (bracket x a)
  move : ∀ {d s a}, has d s a → has d s (bracket a (transport E Ψ))
  time : has 0 0 (clockOp E Ψ)
  factor : has 0 0 (expOp E Ψ)
  half : has 0 0 (constantFamily (fun _ => 1/2))
  scaleSq : has 2 0 (constantFamily (fun w => s w ^ 2))
  kappa : has 2 0 (constantFamily gap)

def ScalarClass.toCoefficients (C : ScalarClass E Ψ) : Coefficients E Ψ where
  has := C.has
  size := by
    intro d t a ha
    have h := C.vert ha
    have hx : ∀ i : Index E, Vertical (scale E Ψ) d t (bracket (dirs xiProj i) a) :=
      fun i => C.vert (C.partials (Derivative.base i) ha)
    exact horizontal_graph.coefficient (norming E Ψ) h hx (by rw [C.self ha]; exact h)
      (by rw [C.self ha]; exact hx)
  commute := C.commute
  self := C.self
  partials := C.partials
  move := C.move
  time := C.time
  factor := C.factor
  half := C.half
  scaleSq := C.scaleSq
  kappa := C.kappa

end
end OnePatch.Angular.Calculus.Realization
