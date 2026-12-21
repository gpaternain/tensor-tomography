import MLLine

namespace OnePatch.Midpoint
open Metric Real OnePatch.Physical.Geometry.Contour
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 170000

/-- A holomorphic function vanishing on the real ball vanishes on the smaller
complex ball used for the joint Fourier representative. -/
theorem vanish_real {p : ℕ} {g : (Fin p → ℂ) → ℂ} {R : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ g (ball 0 R))
    (he : ∀ x ∈ ball (0 : Fin p → ℝ) R, g (realAngles x) = 0) :
    ∀ z ∈ ball 0 (R/16), g z = 0 := by
  have hd' := hd.continuousOn.mono (closedBall_subset_ball (half_lt_self hR))
  obtain ⟨C,hb⟩ := (isCompact_closedBall (0 : Fin p → ℂ) (R/2)).exists_bound_of_continuousOn hd'
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0 (mem_closedBall_self (half_pos hR).le))
  intro z hz
  by_contra hne
  have hp := norm_pos_iff.mpr hne
  let w := 1 + C / ‖g z‖
  have hw : 1 ≤ w := le_add_of_nonneg_right (by positivity)
  have hw' : 0 < w := zero_lt_one.trans_le hw
  have hb' : C/w^2 * exp (2 * log w) = C := by
    rw [two_mul,exp_add,exp_log hw',← sq,div_mul_cancel₀ _ (by positivity)]
  have h := propagate_ball (δ := 1/4) (M := C/w^2) (B := 2 * log w) (half_pos hR)
    (by positivity) (mul_nonneg (by norm_num) (log_nonneg hw)) (by norm_num) (by norm_num)
    (hd.mono (ball_subset_ball (half_lt_self hR).le))
    (fun y hy => (hb y (ball_subset_closedBall hy)).trans_eq hb'.symm)
    (fun x hx => by rw [he x (ball_subset_ball (half_lt_self hR).le hx),norm_zero]; positivity)
    (z := z) (by rw [show R/2*(1/4)/2 = R/16 by ring]; exact hz)
  rw [show 2 * log w * (2*(1/4)) = log w by ring,exp_log hw'] at h
  have hwc : w * ‖g z‖ ≤ C :=
    (mul_le_mul_of_nonneg_left h hw'.le).trans_eq (by field_simp; ring)
  unfold w at hwc
  rw [add_mul,one_mul,div_mul_cancel₀ C hp.ne'] at hwc
  exact (not_le_of_gt (lt_add_of_pos_left C hp)) hwc

end
end OnePatch.Midpoint
