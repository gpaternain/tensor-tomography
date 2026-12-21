import RResolvent
import RCharacteristic
import RFrequency

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

open Denominator
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*}

variable (E Ψ) in
def clockOp : Family E Ψ := fun _ => mult timeProj.hasTemperateGrowth
variable (E Ψ) in
def expOp : Family E Ψ := fun _ => mult (timeFactor_temp timeProj)
variable (E Ψ) in
def HBop : Family E Ψ := HB Finset.univ (clockOp E Ψ) (expOp E Ψ) (dirs etaProj) (dirs xiProj)
variable (E Ψ) in
def baseB : Family E Ψ := Denominator.B Finset.univ (constantFamily (fun w => s w ^ 2))
    (expOp E Ψ) (dirs etaProj)
variable (E Ψ) in
def baseT : Family E Ψ := Denominator.T Finset.univ (constantFamily (fun w => s w ^ 2))
    (expOp E Ψ) (constantFamily gap) (dirs etaProj)

theorem clock_acts : Acts (clockOp E Ψ) (fun _ z => z.1) :=
  by
    intro w v z
    exact rep_mult (timeProj (E := E)).hasTemperateGrowth v z
theorem exp_acts : Acts (expOp E Ψ) (fun _ z => timeFactor z.1) :=
  by
    intro w v z
    exact rep_mult (timeFactor_temp (timeProj (E := E))) v z

theorem B_acts : Acts (baseB E Ψ) bb := by
  apply ((constant_acts (fun w => s w ^ 2)).sub (exp_acts.mul (lap_acts etaProj))).congr
  intro w z
  rw [mul_neg,sub_neg_eq_add]
  rfl

theorem T_acts : Acts (baseT E Ψ) tt := B_acts.add (constant_acts gap)

theorem B_inverse : isInverse (baseB E Ψ) (Binv E Ψ) :=
  B_acts.inverse B_inv_acts bb_ge

theorem T_inverse : isInverse (baseT E Ψ) (Tinv E Ψ) :=
  T_acts.inverse T_inv_acts tt_ge

theorem HB_acts : Acts (HBop E Ψ) (fun _ z =>
    timeFactor z.1 * (2*z.1*‖z.2.2‖^2 - 2*⟪z.2.2,z.2.1⟫)) := by
  have two : Acts (2 : Family E Ψ) (fun _ _ => 2) := by simpa using
    (Acts.nat (E := E) (Ψ := Ψ) 2)
  have lap := (((two.mul clock_acts).mul exp_acts).mul (lap_acts etaProj)).neg
  have mix := (two.mul exp_acts).mul (mixed_acts etaProj xiProj)
  apply (lap.add mix).congr
  intro w z
  change -(2*z.1*timeFactor z.1 * -‖z.2.2‖^2) +
    2*timeFactor z.1 * -⟪z.2.2,z.2.1⟫ = _
  ring

theorem principal_acts : Acts (transportSymbol (orig E Ψ) (HBop E Ψ)) principalSymbol :=
  ((mass_acts.mul HB_acts).mul B_inv_acts).neg

theorem principal_star : star (transportSymbol (orig E Ψ) (HBop E Ψ)) =
    transportSymbol (orig E Ψ) (HBop E Ψ) := principal_acts.sym

variable (E) in
def fourierFlow (w : Setting Ψ) :=
  makeFlow (principal_acts (E := E)) w

end
end OnePatch.Angular.Calculus.Realization
