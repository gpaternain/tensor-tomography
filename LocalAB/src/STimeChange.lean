import SBase
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Midpoint OnePatch.Angular.Calculus.Realization
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6500

namespace SprayPatch

/-- The time coordinate of a chord is a valid local parameter.
Only continuity of its speed and a nonzero speed at the mark enter. -/
theorem invert_clock {a : ℝ} {u v : ℝ → ℝ}
    (ha : u a = 0) (hv : v a ≠ 0)
    (hd : ∀ᶠ s in 𝓝 a, HasDerivAt u (v s) s)
    (hc : ∀ᶠ s in 𝓝 a, ContinuousAt v s) :
    ∃ r : ℝ → ℝ, r 0 = a ∧ ∀ᶠ t in 𝓝 0,
      u (r t) = t ∧ v (r t) ≠ 0 ∧ HasDerivAt r (v (r t))⁻¹ t := by
  have h := hasStrictDerivAt_of_hasDerivAt_of_continuousAt hd hc.self_of_nhds
  let r := h.localInverse u (v a) a hv
  have hl : ∀ᶠ s in 𝓝 a, r (u s) = s :=
    (h.hasStrictFDerivAt_equiv hv).eventually_left_inverse
  refine ⟨r,?_,?_⟩
  · rw [← ha]; exact hl.self_of_nhds
  rw [← ha,← h.map_nhds_eq hv,eventually_map]
  filter_upwards [hl.eventually_nhds,hd.eventually_nhds,hc,hc.self_of_nhds.tendsto.eventually_ne hv]
    with s hs hd' hc' hn
  rw [hs.self_of_nhds]
  exact ⟨rfl,by rwa [ha],((hasStrictDerivAt_of_hasDerivAt_of_continuousAt hd' hc').to_local_left_inverse
    hn hs).hasDerivAt⟩

end SprayPatch

end
end OnePatch.Physical.Geometry.Contour
