import PMChart
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Real
open scoped RealInnerProductSpace ContDiff ENat
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6400

open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} {R : LocalSpray E ι} {ε : ℝ}

/-- A smooth transverse cutoff is constant along the spray whenever its
label map is constant along the spray. -/
theorem transported_zero {L : ((ℝ × E) × E) → E × E} {z : (ℝ × E) × E}
    (hL : DifferentiableAt ℝ L z) (h0 : fderiv ℝ L z (R.field ε z) = 0)
    {β : E × E → ℝ} (hb : ContDiff ℝ ∞ β) :
    R.derivative ε (β ∘ L) z = 0 := by
  rw [LocalSpray.derivative,fderiv_comp z (hb.differentiable (by simp) (L z)) hL,
    ContinuousLinearMap.comp_apply,h0,map_zero]

/-- The directional derivative depends only on the germ at the point. -/
theorem derivative_local {a d : (ℝ × E) × E → ℝ} {z : (ℝ × E) × E}
    (h : a =ᶠ[𝓝 z] d) : R.derivative ε a z = R.derivative ε d z :=
  DFunLike.congr_fun (h.fderiv_eq (𝕜 := ℝ)) (R.field ε z)

end
end OnePatch.Angular.Calculus.Realization
