import RPolynomial
import FlowPrincipal
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*}
variable (E Ψ) in
abbrev symOp := transportSymbol (orig E Ψ) (HBop E Ψ)

def lowEnergy (w : Setting Ψ) (v : Test E) : ℝ :=
  ∫ z : Phase E, if ‖z.2.2‖ ≤ s w then ‖rep v z‖ ^ 2 else 0

theorem low_nonneg (w : Setting Ψ) (v : Test E) : 0 ≤ lowEnergy w v := by
  apply integral_nonneg
  intro z
  dsimp only [Pi.zero_apply]
  split
  · exact sq_nonneg _
  · exact le_rfl

/-- Principal estimate on the whole test space with the exact low frequency term. -/
theorem principal_energy (w : Setting Ψ) (v : Test E) :
    ‖(fourier E Ψ).lift w 0 0 1 v‖ ^ 2 + 2 * ‖action w (transport E Ψ) v‖ ^ 2 ≤
      2 * ‖action w (symOp E Ψ + transport E Ψ) v‖ ^ 2 +
      (8 + (w.N:ℝ)) * lowEnergy w v := by
  let S := symOp E Ψ
  let Y := transport E Ψ
  have sym : ∀ u x, ⟪action w S u,x⟫ = ⟪u,action w S x⟫ := by
    intro u x
    have a := action_adj w S u x
    rw [show star S = S from principal_star] at a
    exact a
  have skew : ∀ u x, ⟪action w Y u,x⟫ = -⟪u,action w Y x⟫ := by
    intro u x
    have a := action_adj w Y u x
    rw [show star Y = -Y from transport_star,map_neg] at a
    change ⟪-action w Y u,x⟫ = _ at a
    rw [inner_neg_left] at a
    exact (neg_neg _).symm.trans (congrArg Neg.neg a)
  have h := (fourierFlow E w).principal (pairing_eq w) v 0 (measurable_eta w)
    (b := Real.sqrt (lowEnergy w v)) (by rw [Real.sq_sqrt (low_nonneg w v)]; exact le_rfl)
  have hn : (fourierFlow E w).N = w.N := rfl
  have hz : action w 0 v = 0 := by simp
  rw [hn,Real.sq_sqrt (low_nonneg w v),hz,map_zero,norm_zero,add_zero] at h
  have e : ‖action w (S + Y) v‖ ^ 2 =
      ‖action w S v‖ ^ 2 + ‖action w Y v‖ ^ 2 + ⟪action w (bracket S Y) v,v⟫ :=
    split_energy _ _ sym skew v
  change ‖(fourier E Ψ).lift w 0 0 1 v‖ ^ 2 + 2 * ‖action w Y v‖ ^ 2 ≤
      2 * ‖action w (S + Y) v‖ ^ 2 + _
  unfold S Y symOp at *
  linarith only [e,h]

theorem principal_coercive (w : Setting Ψ) (v : Test E) :
    8 * ‖v‖ ^ 2 + 2 * ‖action w (transport E Ψ) v‖ ^ 2 ≤
      2 * ‖action w (symOp E Ψ + transport E Ψ) v‖ ^ 2 +
      (8 + (w.N:ℝ)) * lowEnergy w v :=
  (add_le_add (FourierData.coercive (F := fourier E Ψ) (w := w) (pairing_eq w) v) le_rfl).trans
    (principal_energy w v)

end
end OnePatch.Angular.Calculus.Realization
