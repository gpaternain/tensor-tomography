import PMFlowShear
import PMFlowBase
import PMCoordinate

/-! The physical transport differentiates along the straight line with
slope q. The sign of the shear is the sign in the Fourier generator. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6400

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*}

theorem physical_shear (w : Setting Ψ) (i : Index E) (v : Test E) (y : ℝ × E) (q : E) :
    physical (applyOp (shearLetter (stdOrthonormalBasis ℝ E i)) v) y q =
      (⟪stdOrthonormalBasis ℝ E i,q⟫ : ℂ) * physical (action w (dirs xiProj i) v) y q := by
  rw [shear_factor w,physical_coordinate]

theorem physical_transport (w : Setting Ψ) (v : Test E) (t : ℝ) (x q : E) :
    HasDerivAt (fun h : ℝ => physical v (t+h,x+h • q) q)
      (physical (action w (transport E Ψ) v) (t,x) q) 0 := by
  change HasDerivAt _ (physical (applyOp (generator E) v) (t,x) q) 0
  simp only [physical_generator,physical_shear w]
  exact physical_line_derivative w v t x q q

end
end OnePatch.Angular.Calculus.Realization
