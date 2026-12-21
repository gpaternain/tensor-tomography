import MLDisc

/-! Propagation from a real ball to a smaller complex ball along affine complex lines. -/
namespace OnePatch.Midpoint
open OnePatch.Physical.Geometry.Contour
open Filter Set Metric
open scoped Topology
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

variable {p : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem angles_ball {R : ℝ} (hR : 0 < R) {x : Fin p → ℝ} :
    realAngles x ∈ ball 0 R ↔ x ∈ ball 0 R := by
  simp only [mem_ball_zero_iff,pi_norm_lt_iff hR,realAngles,Complex.norm_real]

/-- The small complex ball has radius Rδ/2. The argument works for the sup norm
in any finite dimension and a complex normed target. -/
theorem propagate_ball {g : (Fin p → ℂ) → H} {R M B δ : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hB : 0 ≤ B) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hd : DifferentiableOn ℂ g (ball 0 R))
    (hg : ∀ z ∈ ball 0 R, ‖g z‖ ≤ M * Real.exp B)
    (hr : ∀ x ∈ ball 0 R, ‖g (realAngles x)‖ ≤ M) {z : Fin p → ℂ}
    (hz : z ∈ ball 0 (R*δ/2)) : ‖g z‖ ≤ M * Real.exp (B * (2*δ)) := by
  let line := fun (w : ℂ) (i : Fin p) => ((z i).re : ℂ) + w * (((z i).im / δ : ℝ) : ℂ)
  have hl (w : ℂ) (hw : ‖w‖ ≤ 1) : line w ∈ ball 0 R := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hR]
    intro i
    have hi := (norm_le_pi_norm z i).trans_lt (mem_ball_zero_iff.mp hz)
    have hx : |(z i).re| < R/2 := (Complex.abs_re_le_norm _).trans_lt
      (hi.trans_le (by nlinarith))
    have hy : |(z i).im / δ| < R/2 := by
      rw [abs_div,abs_of_pos hδ,div_lt_iff₀ hδ]
      exact (Complex.abs_im_le_norm _).trans_lt (hi.trans_le (by linarith))
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    have hy' := (mul_le_of_le_one_left (abs_nonneg ((z i).im / δ)) hw).trans_lt hy
    linarith
  have he : line (δ * Complex.I) = z := by
    funext i
    apply Complex.ext
    · simp [line]
    simp [line, mul_div_cancel₀ _ hδ.ne']
  have hd' : Differentiable ℂ line := by unfold line; fun_prop
  have ht : ∀ w : ℂ, ‖w‖ ≤ 1 → w.im = 0 → ‖(g ∘ line) w‖ ≤ M := by
    intro w hw him
    let x : Fin p → ℝ := fun i => (line w i).re
    have eq : line w = realAngles x := by
      funext i
      apply Complex.ext
      · simp [realAngles,x]
      simp [line,realAngles,Complex.mul_im,him]
    change ‖g (line w)‖ ≤ M
    rw [eq]
    apply hr
    rw [← angles_ball hR, ← eq]
    exact hl w hw
  have h := half_disc (g := g ∘ line) hM hB hδ hδ'
    (fun w hw => (hd.differentiableAt (isOpen_ball.mem_nhds (hl w hw))).comp w (hd' w))
    (fun w hw => hg _ (hl w hw)) ht
  simpa only [Function.comp_apply,he] using h

end
end OnePatch.Midpoint
