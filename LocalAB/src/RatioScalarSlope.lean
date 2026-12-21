import WeightRatios
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! First and second directional derivatives of the quadratic symbol B. -/
namespace OnePatch.Angular.Calculus
open Real
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 700000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def slopeD (t : ℝ) (x i : E) : ℝ := exp (t ^ 2) * (2 * ⟪x,i⟫)

def slopeDD (t : ℝ) (i j : E) : ℝ := exp (t ^ 2) * (2 * ⟪i,j⟫)

private theorem affine_slope (x i : E) :
    HasDerivAt (fun z : ℝ => x + z • i) i 0 := by
  simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const i).const_add x)

theorem slope_first (s t : ℝ) (x i : E) :
    HasDerivAt (fun z : ℝ => slopeB s t (x + z • i)) (slopeD t x i) 0 := by
  simpa only [slopeB, slopeD, zero_smul, add_zero] using
    (((affine_slope x i).norm_sq.const_mul (exp (t ^ 2))).const_add (s ^ 2))

theorem slope_second (t : ℝ) (x i j : E) :
    HasDerivAt (fun z : ℝ => slopeD t (x + z • j) i) (slopeDD t i j) 0 := by
  have h := HasDerivAt.inner ℝ (affine_slope x j) (hasDerivAt_const (0 : ℝ) i)
  simpa only [slopeD, slopeDD, inner_zero_right, zero_add, real_inner_comm i j] using
    ((h.const_mul 2).const_mul (exp (t ^ 2)))

end
end OnePatch.Angular.Calculus
