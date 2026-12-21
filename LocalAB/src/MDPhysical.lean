import MDPhase

/-! A slope operator is minus the directional derivative of its physical representative. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 7000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*}


theorem physical_direction (w : Setting Ψ) (i : Index E) (v : Test E)
    (y : ℝ × E) (q : E) :
    HasDerivAt (fun t : ℝ => physical v y (q + t • stdOrthonormalBasis ℝ E i))
      (-physical (action w (dirs etaProj i) v) y q) 0 := by
  have hd := synth_direction (basePhysical_int v y)
    (basePhysical_int (action w (dirs etaProj i) v) y) q (stdOrthonormalBasis ℝ E i)
    (basePhysical_direction w i v y)
  simpa only [physical,mul_neg] using
    hd.const_mul ((jac (finrank ℝ E) : ℂ)⁻¹)

end
end OnePatch.Angular.Calculus.Realization
