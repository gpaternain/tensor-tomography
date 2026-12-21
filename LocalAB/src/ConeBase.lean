import ContactBaseExtension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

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

namespace ContactChart

omit [FiniteDimensional ℝ Z] in
theorem Adapted.base_smooth {σ : E → E →L[ℝ] E} (h : Adapted c p s σ C)
    (hd : (fderiv ℝ C.χ p.1).IsInvertible) :
    ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ C.base y := by
  have hx : ∀ᶠ x in 𝓝 p.1, C.base (C.χ x) = x := by
    have ht : Tendsto (fun x : E => (x,p.2)) (𝓝 p.1) (𝓝 p) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually C.inverse] with x hx
    exact hx.1
  have di : ContinuousAt (fderiv ℝ C.χ) p.1 :=
    (show ContDiffAt ℝ ∞ (fderiv ℝ C.χ) p.1 from
      C.smooth.self_of_nhds.fderiv_right (by simp)).continuousAt
  have hi : ∀ᶠ x in 𝓝 p.1, (fderiv ℝ C.χ x).IsInvertible :=
    (inverse_near (Z := Z) di hd).2
  filter_upwards [C.back.eventually C.smooth,C.back.eventually hi,h.right,
    C.back.eventually hx.eventually_nhds] with y hy hy' hright he
  obtain ⟨A,hA⟩ := hy'
  have hv : HasFDerivAt C.χ (A : E →L[ℝ] Space Z) (C.base y) := by
    rw [hA]
    exact (hy.differentiableAt (by simp)).hasFDerivAt
  have hv' := hy.to_localInverse hv (by simp)
  have hq := (hy.hasStrictFDerivAt' hv (by simp)).localInverse_unique (g := C.base) he
  rw [hright] at hv' hq
  exact hv'.congr_of_eventuallyEq hq

end ContactChart
end
end OnePatch.Physical.Geometry.Contour
