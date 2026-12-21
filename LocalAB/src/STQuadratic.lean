import PMGerm

/-! Restrictions of linear and bilinear forms to an affine slope chart. -/
namespace OnePatch.Physical.Geometry.Contour
open Filter Function Module Real OnePatch.Angular.Calculus.Realization
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6400

variable {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {v : ℝ × E → E → ℂ} {y : ℝ × E} {q : E}

theorem linear_slope (a : Y) (L : E →L[ℝ] Y) (f : Y →L[ℝ] ℂ)
    (h : ∀ᶠ z in 𝓝 q, v y z = f (a + L z)) :
    QuadraticSlope v y q := by
  refine ⟨f a,f.comp L,0,?_⟩
  filter_upwards [h] with z hz
  simp [hz]

theorem bilinear_slope (a : Y) (L : E →L[ℝ] Y) (f : Y →L[ℝ] Y →L[ℝ] ℂ)
    (h : ∀ᶠ z in 𝓝 q, v y z = f (a + L z) (a + L z)) :
    QuadraticSlope v y q := by
  let B := ((ContinuousLinearMap.compL ℝ E Y ℂ).flip L).comp (f.comp L)
  refine ⟨f a a,(f a).comp L + (f.flip a).comp L,B,?_⟩
  filter_upwards [h] with z hz
  simp only [hz,map_add,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,B,ContinuousLinearMap.compL_apply]
  abel

end
end OnePatch.Physical.Geometry.Contour
