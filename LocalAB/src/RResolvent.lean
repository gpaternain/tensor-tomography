import RAction
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*}

variable (E Ψ) in
abbrev scale := (fourier E Ψ).scale (Setting.tail Ψ) action Setting.radius Setting.tends
  (fun w => w.positive.le)

variable (E Ψ) in
def Binv : Family E Ψ := familyMult (a := fun w z => (bb w z)⁻¹)
  (fun w => temp_inv (bb_temp w) (bb_ge w))

variable (E Ψ) in
def Tinv : Family E Ψ := familyMult (a := fun w z => (tt w z)⁻¹)
  (fun w => temp_inv (tt_temp w) (tt_ge w))

def constantFamily (k : Setting Ψ → ℝ) : Family E Ψ :=
  familyMult (a := fun w _ => k w) (fun _ => HasTemperateGrowth.const _)

theorem constant_acts (k : Setting Ψ → ℝ) :
    Acts (constantFamily k : Family E Ψ) (fun w _ => k w) :=
  fun _ => rep_mult _

variable (E Ψ) in
def numOp : Family E Ψ := constantFamily (fun w => w.N * gap w)

theorem num_acts : Acts (numOp E Ψ) (fun w _ => w.N * gap w) := constant_acts _
theorem B_inv_acts : Acts (Binv E Ψ) (fun w z => (bb w z)⁻¹) := fun _ => rep_mult _
theorem T_inv_acts : Acts (Tinv E Ψ) (fun w z => (tt w z)⁻¹) := fun _ => rep_mult _

theorem B_bound : Bound (scale E Ψ) resol (Binv E Ψ) := by
  apply FourierData.bound_B_inv
  exact B_inv_acts.dominated (fun p => inv_nonneg.mpr p.B_pos.le)
    (fun w z h => congrArg Inv.inv (bb_eq w z h))

theorem T_bound : Bound (scale E Ψ) resol (Tinv E Ψ) := by
  apply FourierData.bound_T_inv
  apply T_inv_acts.dominated (fun p => inv_nonneg.mpr p.T_pos.le)
  intro w z h
  rw [tt,bb_eq w z h]
  rfl

theorem weighted_T_bound : Bound (scale E Ψ) mass (numOp E Ψ * Tinv E Ψ) := by
  apply FourierData.bound_weighted_T_inv
  apply (num_acts.mul T_inv_acts).dominated
    (fun p => div_nonneg (mul_nonneg (Nat.cast_nonneg _) p.gap) p.T_pos.le)
  intro w z h
  rw [tt,bb_eq w z h,div_eq_mul_inv]
  rfl

variable (E Ψ) in
def orig := Denominator.factors (numOp E Ψ) (Binv E Ψ) (Tinv E Ψ)

theorem mass_acts : Acts (orig E Ψ).m mm := by
  have h : Acts (8 : Family E Ψ) (fun _ _ => 8) := by simpa using
    (Acts.nat (E := E) (Ψ := Ψ) 8)
  apply (h.add (num_acts.mul T_inv_acts)).congr
  intro w z
  rw [mm,M,div_eq_mul_inv]
  rfl

end
end OnePatch.Angular.Calculus.Realization
