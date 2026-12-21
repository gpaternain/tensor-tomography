import RIntertwine
import RatioScalarCubic

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

open SymbolAction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*}

def slice (t : ℝ) (x : E) : Test E →+ (E → ℂ) where
  toFun v y := rep v (t,x,y)
  map_zero' := by ext1 y; simp
  map_add' := by intro v u; ext1 y; simp

/-- With the positive Fourier phase of Packets.analysis, the physical
coordinate acts by -i times the frequency derivative. -/
def coordinate (i : E) : Family E Ψ := -imaginary * (fun _ => diffOp (ed i))

theorem slice_deriv (t : ℝ) (x : E) (v : Test E) (y i : E) :
    HasDerivAt (fun r : ℝ => slice t x v (y + r • i))
      (fderiv ℝ (rep v) (t,x,y) (ed i)) 0 := by
  have h : HasDerivAt (fun r : ℝ => ((t,x,y+r • i) : Phase E)) (ed i) 0 := by
    simpa only [ed,one_smul] using (hasDerivAt_const (0:ℝ) t).prodMk
      ((hasDerivAt_const (0:ℝ) x).prodMk (((hasDerivAt_id' (0:ℝ)).smul_const i).const_add y))
  exact (rep v).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)

theorem coordinates (w : Setting Ψ) (t : ℝ) (x : E) :
    Coordinates (action w) (slice t x) (-Complex.I) coordinate where
  reg v y i := (slice_deriv t x v y i).differentiableAt
  coord v y i := by
    rw [lineDeriv,(slice_deriv t x v y i).deriv]
    change rep (-rotate (applyOp (diffOp (ed i)) v)) (t,x,y) = _
    rw [map_neg,neg_mul]
    exact congrArg Neg.neg ((rep_rotate _ _).trans (by rw [rep_diffOp]))

theorem filter_slice (w : Setting Ψ) {t : ℝ} (h : |t| ≤ 1/4) (x : E) :
    Represents (action w) (slice t x) (filterOp E Ψ) 1 (slopeW w.N (gap w) (s w) t) := by
  intro v y
  change rep (action w (filterOp E Ψ) v) (t,x,y) = _ * rep v (t,x,y)
  rw [filter_acts w v,spectral,bb,timeFactor_eq h,one_mul,Complex.real_smul]
  rfl

theorem recover_slice (w : Setting Ψ) {t : ℝ} (h : |t| ≤ 1/4) (x : E) :
    Represents (action w) (slice t x) (recoverOp E Ψ) 1
      (fun y => (slopeW w.N (gap w) (s w) t y)⁻¹) := by
  intro v y
  have e : reciprocal w (t,x,y) = (slopeW w.N (gap w) (s w) t y)⁻¹ := by
    have hr := reciprocal_eq w (t,x,y)
    rw [spectral,bb,timeFactor_eq h] at hr
    exact (inv_eq_of_mul_eq_one_right hr).symm
  change rep (action w (recoverOp E Ψ) v) (t,x,y) = _ * rep v (t,x,y)
  rw [recover_acts w v,e,one_mul,Complex.real_smul]

end
end OnePatch.Angular.Calculus.Realization
