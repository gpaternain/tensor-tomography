import SGStrict
import Mathlib.Analysis.InnerProductSpace.Calculus
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400

variable {E V H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {c : VelocityChart E V} {L : E × V → H} {p q : E × V} {τ : ℝ}


open Metric Glancing

def ballFunction (x : E) : ℝ := ‖x‖ ^ 2 - 1

omit [InnerProductSpace ℝ E] in
theorem ball_zero (x : E) : x ∈ sphere (0:E) 1 ↔ ballFunction x = 0 := by
  rw [mem_sphere,dist_zero_right,ballFunction]
  constructor
  · intro h
    rw [h]
    norm_num
  · intro h
    nlinarith [norm_nonneg x]

/-- The only curvature condition here is strict convexity on the boundary. -/
theorem strict_ball {g : Frame E}
    (pos : ∀ z : E × E, z.1 ∈ sphere (0:E) 1 → ‖z.2‖ = 1 → along g ballFunction z = 0 →
      0 < fderiv ℝ (along g ballFunction) z (geodesicField g z)) :
    StrictBoundary g ballFunction (ball (0:E) 1) := by
  refine ⟨(contDiff_norm_sq ℝ).sub contDiff_const,?_,?_,?_,fun z h => pos z ((ball_zero _).mpr h)⟩
  · intro x
    rw [mem_ball,dist_zero_right,ballFunction]
    constructor <;> intro h <;> nlinarith [norm_nonneg x]
  · intro x
    rw [closure_ball _ one_ne_zero,mem_closedBall,dist_zero_right,ballFunction]
    constructor <;> intro h <;> nlinarith [norm_nonneg x]
  · intro x hx hz
    have hn := (ball_zero x).mpr hx
    rw [mem_sphere,dist_zero_right] at hn
    have he := DFunLike.congr_fun hz x
    have hd := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (1:ℝ)
    rw [show fderiv ℝ ballFunction x = _ from hd.fderiv] at he
    simp [real_inner_self_eq_norm_sq,hn] at he

end
end OnePatch.Physical.Geometry.Contour
