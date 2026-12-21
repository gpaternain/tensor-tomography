import ScaleWeight

/-! Sharp pointwise multipliers for the unperturbed operators.
No differentiation of the spatial coefficients or the cutoffs enters. -/
namespace OnePatch.Angular.Calculus.Mode
open Real
noncomputable section
set_option maxHeartbeats 1600000

variable {E X : Type*} [NormedAddCommGroup E] [NormedAddCommGroup X]
    (p : Mode E X) (b j t : ℤ)

theorem dq : p.weight b (j-1) t * ‖p.η‖ ≤ p.weight b j t :=
  (mul_le_mul_of_nonneg_left p.eta_le (p.weight_pos ..).le).trans_eq (p.shift_j ..)

theorem dx : p.weight b (j-1) (t-1) * ‖p.ξ‖ ≤ p.weight b j t := by
  refine (mul_le_mul_of_nonneg_left p.xi_le (p.weight_pos ..).le).trans_eq ?_
  rw [← mul_assoc,p.shift_j,p.shift_t]

theorem scale : p.weight b (j-1) t * p.s ≤ p.weight b j t :=
  (mul_le_mul_of_nonneg_left p.freq_ge (p.weight_pos ..).le).trans_eq (p.shift_j ..)

theorem shift_two : p.weight b (j-2) t * p.freq^2 = p.weight b j t := by
  rw [show j-2 = j-1-1 by omega,sq,← mul_assoc,p.shift_j,p.shift_j]

theorem B_bound : p.weight b (j-2) t * p.B ≤ exp (1/16) * p.weight b j t := by
  refine (mul_le_mul_of_nonneg_left p.B_le (p.weight_pos ..).le).trans_eq ?_
  rw [mul_left_comm,p.shift_two]

theorem inv_bound {u : ℝ} (hu : p.B ≤ u) :
    p.weight b (j-(-2)) t * u⁻¹ ≤ p.weight b j t := by
  rw [← div_eq_mul_inv,div_le_iff₀ (p.B_pos.trans_le hu)]
  have h := mul_le_mul_of_nonneg_left (p.B_ge.trans hu) (p.weight_pos b j t).le
  rw [← p.shift_two b (j-(-2)) t,show j-(-2)-2 = j by omega] at *
  exact h

theorem inv_B : p.weight b (j-(-2)) t * p.B⁻¹ ≤ p.weight b j t :=
  p.inv_bound b j t le_rfl

theorem inv_T : p.weight b (j-(-2)) t * p.T⁻¹ ≤ p.weight b j t :=
  p.inv_bound b j t p.T_ge

theorem weighted_inv_T : p.weight (b-1) j t * (p.N * p.κ / p.T) ≤ p.weight b j t := by
  have h : p.N * p.κ / p.T ≤ p.mass := le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8)
  exact (mul_le_mul_of_nonneg_left h (p.weight_pos ..).le).trans_eq (p.shift_b ..)

theorem graph : p.weight b j 1 ≤ p.weight b j 0 + p.weight b (j-1) 0 * ‖p.ξ‖ := by
  have hf := p.freq_pos
  have h : p.bracket ≤ 1 + ‖p.ξ‖ / p.freq := by
    apply sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [show 0 ≤ ‖p.ξ‖ / p.freq by positivity]⟩
  have he := p.shift_t b j 1
  rw [sub_self] at he
  rw [← he]
  refine (mul_le_mul_of_nonneg_left h (p.weight_pos ..).le).trans_eq ?_
  rw [mul_add,mul_one,← p.shift_j b j 0]
  field_simp
  ring

/-- The dual index reverses the half-integer exponent. -/
theorem dual : p.weight b j t * p.weight (-1-b) (-j) (-t) = 1 := by
  have hm := p.mass_pos
  have hf := p.freq_pos
  have hr := p.bracket_pos
  unfold weight
  calc
    _ = (√p.mass)^2 * (p.mass^b * p.mass^(-1-b)) * (p.freq^j * p.freq^(-j)) *
        (p.bracket^t * p.bracket^(-t)) := by ring
    _ = 1 := by
      rw [sq_sqrt hm.le,← zpow_add₀ hm.ne',← zpow_add₀ hf.ne',← zpow_add₀ hr.ne',
        show b+(-1-b) = -1 by omega,add_neg_cancel,add_neg_cancel,zpow_neg_one,
        zpow_zero,zpow_zero,mul_inv_cancel₀ hm.ne',mul_one,mul_one]

end
end OnePatch.Angular.Calculus.Mode
