import RCoeff
import REnergy
import OrderedDecay

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

open Denominator
set_option maxRecDepth 6500
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*} (C : Coefficients E Ψ)

def shifted (φ : Family E Ψ →+* Family E Ψ) :=
  factors (numOp E Ψ) (φ (Binv E Ψ)) (φ (Tinv E Ψ))

structure Shift (φ : Family E Ψ →+* Family E Ψ) : Prop where
  fixTime : φ (clockOp E Ψ) = clockOp E Ψ
  fixExp : φ (expOp E Ψ) = expOp E Ψ
  fixConstant : ∀ k, φ (constantFamily k) = constantFamily k
  slope : ∀ i : Index E, C.has 1 1 (φ (dirs etaProj i) - dirs etaProj i)
  base : ∀ i : Index E, C.has 1 1 (φ (dirs xiProj i) - dirs xiProj i)

variable {C} {φ : Family E Ψ →+* Family E Ψ}

theorem Shift.fractions (h : Shift C φ) :
    FractionData C.letters (numOp E Ψ) (orig E Ψ) (shifted φ) ∧
    Change C.letters hbGrade (HBop E Ψ) (φ (HBop E Ψ)) ∧
    Change C.letters principal (symOp E Ψ) (φ (symOp E Ψ)) := by
  have hq : ∀ i ∈ (Finset.univ : Finset (Index E)),
      Change C.letters (dGrade 0) (dirs etaProj i) (φ (dirs etaProj i)) := by
    intro i _
    have he := C.differential.shift (Derivative.slope i) (h.slope i)
    rw [add_sub_cancel] at he
    exact he
  have hx : ∀ i ∈ (Finset.univ : Finset (Index E)),
      Change C.letters (dGrade 1) (dirs xiProj i) (φ (dirs xiProj i)) := by
    intro i _
    have he := C.differential.shift (Derivative.base i) (h.base i)
    rw [add_sub_cancel] at he
    exact he
  exact Denominator.conjugate (L := C.letters) φ
    (C.differential.coeffWord C.scaleSq) (C.differential.coeffWord C.factor)
    (C.differential.coeffWord C.time) (C.differential.coeffWord C.kappa)
    hq hx (h.fixConstant _) h.fixExp h.fixTime (h.fixConstant _) (h.fixConstant _)
    num_acts.central B_inverse T_inverse B_bound T_bound weighted_T_bound

theorem Shift.principal_eq (h : Shift C φ) :
    transportSymbol (shifted φ) (φ (HBop E Ψ)) = φ (symOp E Ψ) := by
  have hn : φ (numOp E Ψ) = numOp E Ψ := h.fixConstant _
  simp only [symOp,orig,shifted,transportSymbol,factors,map_neg,map_mul,map_add,map_ofNat,hn]

theorem Shift.decay (h : Shift C φ) {J G : Family E Ψ}
    (p : Cutoff C.letters J) (c : Correction C.letters (shifted φ) G) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε, ∀ he : 0 < ε, ε < ρ → ∀ ψ : Ψ ε,
      ∃ A₀ : ℝ, 9 ≤ A₀ ∧ ∀ A, A₀ ≤ A → ∀ N, ∀ hn : 1 ≤ N, ∀ hA : 9 ≤ A,
      let w : Setting Ψ := ⟨ε,ψ,A,N,he,hA,hn⟩
      ∀ (v : Test E) (b K l : ℝ), 0 ≤ b → 0 ≤ K → (8+(N:ℝ))*l^2 ≤ 1 →
      lowEnergy w v ≤ b^2 →
      ‖action w (transport E Ψ + J + φ (symOp E Ψ) + G) v‖ ≤ K * (1/3)^N →
      b ≤ K * (1/3)^N + l*‖v‖ →
      ‖v‖ ≤ 3 * K * (1/2)^N := by
  rw [← h.principal_eq]
  exact ordered_decay (F := fourier E Ψ) (act := action) (L := C.letters)
    (fun w => pairing_eq w) approx (fun w => pairing_adj w) C.half_unit C.adjoints p h.fractions.1 h.fractions.2.1
    c principal_star transport_star (fun w => measurable_eta w) (fourierFlow E) (fun _ => rfl)

end
end OnePatch.Angular.Calculus.Realization
