import FTube
import RLocalSeparator


/-! The double zero at the low-frequency value of the ratio multiplier
gives an exact second-order recurrence with a fixed differentiated input. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory
noncomputable section
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*} (w : Setting Ψ)

def fixedDerivative (v : Test E) : Test E :=
  action w ((expOp E Ψ)^2 * (qLap E Ψ)^2) v

def scaledEight (v : Test E) : Test E :=
  ((256*s w^2)⁻¹)^2 • action w ((baseB E Ψ)^8) v

def residue (v : Test E) : Test E := scaledEight w (fixedDerivative w v)

theorem residue_eq (v : Test E) : residue w v = scaledEight w (fixedDerivative w v) := rfl

def defect (k : ℕ) (v : Test E) : Test E :=
  action w ((1-ratioOp E Ψ)^2 * (ratioOp E Ψ)^k) v

def iterateRatio (v : Test E) (k : ℕ) : Test E :=
  action w ((ratioOp E Ψ)^k) (action w ((baseB E Ψ)^8) v)

end
end OnePatch.Angular.Calculus.Realization
