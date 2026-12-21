import SGWeights

namespace OnePatch.Physical.Geometry.Contour.Glancing
open Set Filter Topology Function
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6800

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

namespace Weights
variable (A : Weights) {f : ℝ × E → Y}

def D₁ : (ℝ × E) →L[ℝ] ℝ × E :=
  (ContinuousLinearMap.fst ℝ ℝ E).prod 0
def D₂ : (ℝ × E) →L[ℝ] ℝ × E :=
  (0 : (ℝ × E) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ E)

def leftPart (D : (ℝ × E) →L[ℝ] ℝ × E) :
    ((ℝ × E) →L[ℝ] Y) →L[ℝ] (ℝ × E) →L[ℝ] Y :=
  (ContinuousLinearMap.compL ℝ (ℝ × E) (ℝ × E) Y).flip D

def derivativeSum (k : ℕ) (f : ℝ × E → Y) (z : ℝ × E) : (ℝ × E) →L[ℝ] Y :=
  leftPart D₁ (A.series (k+1) (next f) z) + leftPart D₂ (A.series k (next f) z)

def term (k i : ℕ) (f : ℝ × E → Y) (z : ℝ × E) : (ℝ × E) →L[ℝ] Y :=
  leftPart D₁ (A.coeff (k+1) i • next f (squareRoot (A.stretch i z))) +
  leftPart D₂ (A.coeff k i • next f (squareRoot (A.stretch i z)))


end Weights

end
end OnePatch.Physical.Geometry.Contour.Glancing
