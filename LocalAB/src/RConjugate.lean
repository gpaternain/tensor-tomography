import RShift
import RIntertwine

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

set_option maxRecDepth 5000
variable {R : Type*} [Ring R]

def conjugate (U : Rˣ) : R →+* R where
  toFun x := ↑U * x * ↑(U⁻¹)
  map_one' := by simp
  map_mul' x y := by simp only [mul_assoc,Units.inv_mul_cancel_left]
  map_add' x y := by rw [mul_add,add_mul]
  map_zero' := by simp

theorem push (U : Rˣ) (x : R) : conjugate U x * ↑U = ↑U * x := by
  change ↑U * x * ↑(U⁻¹) * ↑U = _
  rw [mul_assoc,Units.inv_mul,mul_one]

theorem fix (U : Rˣ) (x : R) (h : x * ↑U = ↑U * x) : conjugate U x = x := by
  change ↑U * x * ↑(U⁻¹) = _
  rw [← h,mul_assoc,Units.mul_inv,mul_one]

/-- The localized right-hand side, with all factors in their physical order. -/
theorem local_identity (U : Rˣ) (W Y S P F χ D : R)
    (hW : (Y+S)*W = W*Y) (hP : (P+F)*W = W*P)
    (hc : χ * ↑U = ↑U * χ) (hd : bracket (Y+χ*P) ↑U = ↑U * D) :
    (Y+χ*P+conjugate U S+χ*conjugate U F) * (↑U*W) =
      ↑U * (W*(Y+P)+(χ-1)*W*P+D*W) := by
  have a : (Y+χ*P) * ↑U = ↑U * (Y+χ*P) + ↑U * D := by
    rw [← hd,bracket]
    abel
  have b : (Y+χ*P+conjugate U S+χ*conjugate U F) * ↑U =
      ↑U * (Y + S + χ*(P+F) + D) := by
    rw [add_mul,add_mul,a,push,mul_assoc χ,push,← mul_assoc χ,hc]
    noncomm_ring
  rw [← mul_assoc,b,mul_assoc,add_mul,add_mul,hW,mul_assoc χ,hP]
  noncomm_ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*} {C : Coefficients E Ψ}

/-- The operator realizing the physical exponential is required as a unit.
The inverse estimates for its conjugates follow from the two derivative shifts. -/
theorem Shift.of_unit (U : (Family E Ψ)ˣ)
    (ht : clockOp E Ψ * ↑U = ↑U * clockOp E Ψ)
    (ha : expOp E Ψ * ↑U = ↑U * expOp E Ψ)
    (hq : ∀ i : Index E, C.has 1 1 (conjugate U (dirs etaProj i) - dirs etaProj i))
    (hx : ∀ i : Index E, C.has 1 1 (conjugate U (dirs xiProj i) - dirs xiProj i)) :
    Shift C (conjugate U) :=
  ⟨fix U _ ht,fix U _ ha,fun k => fix U _ ((constant_acts k).central _),hq,hx⟩

def forcing (U : (Family E Ψ)ˣ) (P χ D : Family E Ψ) :=
  ↑U * (filterOp E Ψ * (transport E Ψ + P) + (χ-1)*filterOp E Ψ*P + D*filterOp E Ψ)

theorem rhs (U : (Family E Ψ)ˣ) (P F χ D : Family E Ψ)
    (hP : filterOp E Ψ * P * recoverOp E Ψ = P+F)
    (hc : χ * ↑U = ↑U * χ) (hd : bracket (transport E Ψ+χ*P) ↑U = ↑U * D) :
    (transport E Ψ + χ*P + conjugate U (symOp E Ψ) + χ*conjugate U F) *
      (↑U * filterOp E Ψ) = forcing U P χ D := by
  apply local_identity U _ _ _ _ _ _ _ intertwine _ hc hd
  rw [← hP,mul_assoc,filter_unit.2,mul_one]

end
end OnePatch.Angular.Calculus.Realization
