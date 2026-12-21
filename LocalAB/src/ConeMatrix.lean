import ConeBase

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric MeasureTheory Boxes OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]
    {c : VelocityChart E V} {w : E × V → ℝ} {p : E × V} {s : E → ℝ}
    {C : ContactChart Z c.ev p s}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z] in
theorem FrameTransport.matrix_invertible (T : FrameTransport c w)
    (h : ContactChart.Adapted c p s T.g.σ C) :
    (T.matrix C.χ p.1).IsInvertible := by
  have r : (ContactChart.frameMap C.χ T.g.σ p.1).IsInvertible := by
    by_contra hn
    obtain ⟨hx,_,he⟩ := C.inverse.self_of_nhds
    rw [h.factor,ContactChart.liftSlope] at he
    simp only [hx,ContinuousLinearMap.inverse_of_not_isInvertible hn,
      ContinuousLinearMap.zero_apply,norm_zero,mul_zero] at he
    exact zero_ne_one he
  exact ContinuousLinearMap.isInvertible_equiv_comp.mp r

omit [FiniteDimensional ℝ Z] in
theorem FrameTransport.inverse_smooth (T : FrameTransport c w)
    (h : ContactChart.Adapted c p s T.g.σ C) (hi : (T.g.σ p.1).IsInvertible) :
    ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ C.base y := by
  apply h.base_smooth
  have hm := T.matrix_invertible h
  obtain ⟨A,e⟩ := hi
  rw [matrix,← e] at hm
  exact ContinuousLinearMap.isInvertible_comp_equiv.mp hm

end
end OnePatch.Physical.Geometry.Contour
