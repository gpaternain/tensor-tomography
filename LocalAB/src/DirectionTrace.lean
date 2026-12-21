import CentreMass

namespace OnePatch.Physical.Geometry.Contour
open Laurent.Circle Topology Filter
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 1200000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Space V × V → ℝ →ᵇ ℂ} {T : ℝ}

def direction (U : Space V × V → ℝ →ᵇ ℂ) (v : Space V × V) (x : Space V × V) :=
  fderiv ℝ U x v

theorem direction_regular (hU : ContDiff ℝ ∞ U) (hs : HasCompactSupport U)
    (hz : ∀ x : Space V × V, x.1.1 < 0 → U x = 0) (v : Space V × V) :
    ContDiff ℝ ∞ (direction U v) ∧ HasCompactSupport (direction U v) ∧
    ∀ x : Space V × V, x.1.1 < 0 → direction U v x = 0 := by
  refine ⟨(hU.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    hs.fderiv_apply ℝ v, ?_⟩
  intro x hx
  have ho : IsOpen {y : Space V × V | y.1.1 < 0} :=
    isOpen_lt (by fun_prop) continuous_const
  have he : U =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact hz y hy
  simp [direction, he.fderiv_eq (𝕜 := ℝ)]

theorem direction_eq (ht : 0 < T) (hU : ContDiff ℝ ∞ U) (v x : Space V × V) (η : ℝ) :
    integral T (direction U v x) η = fderiv ℝ (fun y => integral T (U y) η) x v :=
  (dx_transform ht η (hU.differentiable (by simp) x) v).symm

end
end OnePatch.Physical.Geometry.Contour
