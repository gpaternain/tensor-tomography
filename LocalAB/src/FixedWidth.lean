import WideSize

/-! A single ambient domain accommodates the real selection box, a
neighbourhood of all slope lines in BoxMass.regular, and the thin
three-box region. The real-coordinate and imaginary-coordinate radii
are both fixed at 7c. -/
namespace OnePatch.Physical.Geometry
open Concrete MeasureTheory Boxes Set Metric
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

variable {c q A₀ δ d B J A : ℝ} {V : Type*} [NormedAddCommGroup V]

theorem fixed_contains (p : Parameters c q A₀ δ d B J) (ha : A ≤ A₀) :
    omega V c (δ*A) 3 ⊆ omega V c c 7 := by
  have h₀ := mul_le_mul_of_nonneg_left ha p.delta.le
  exact Set.prod_mono (ball_subset_ball (by linarith only [p.cpos] : 3*c ≤ 7*c))
    (ball_subset_ball (by linarith only [h₀,p.width,p.cpos] : 3*(δ*A) ≤ 7*c))

theorem fixed_real (hc : 0 < c) {x : Coord V} (hx : x ∈ closedQ V (6*c)) :
    (x,(0:V)) ∈ omega V c c 7 := by
  exact ⟨(mem_closedBall.mp hx).trans_lt (by linarith),
    mem_ball_self (by positivity : 0 < 7*c)⟩

variable [NormedSpace ℝ V]

theorem fixed_line (hc : 0 < c) {u : V} (hu : ‖u‖ ≤ 1)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) (2*c)) {x : Coord V} (hx : x ∈ closedQ V (3*c)) :
    (x + shift 0 (z.re • u),z.im • u) ∈ omega V c c 7 := by
  have hw := mem_ball_zero_iff.mp hz
  have he : ‖z.re • u‖ < 2*c := by
    rw [norm_smul,Real.norm_eq_abs]
    exact ((mul_le_of_le_one_right (abs_nonneg _) hu).trans
      (Complex.abs_re_le_norm z)).trans_lt hw
  have hi : ‖z.im • u‖ < 2*c := by
    rw [norm_smul,Real.norm_eq_abs]
    exact ((mul_le_of_le_one_right (abs_nonneg _) hu).trans
      (Complex.abs_im_le_norm z)).trans_lt hw
  refine ⟨?_,mem_ball_zero_iff.mpr (hi.trans (by linarith))⟩
  have hs : ‖shift 0 (z.re • u)‖ < 2*c := by
    rw [norm_shift,abs_zero]
    exact max_lt he (by positivity)
  have h := dist_triangle (x + shift 0 (z.re • u)) x (centre V)
  rw [add_comm x _,dist_add_self_left] at h
  rw [add_comm x _]
  exact h.trans_lt (by linarith only [hs,mem_closedBall.mp hx,hc])

end
end OnePatch.Physical.Geometry
