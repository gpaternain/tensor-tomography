import RBand
import RConjugate

/-! Uniform L² estimates for the actual slab spectrum. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5200

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
variable {Ψ : ℝ → Type*}


theorem exp_energy_upper (w : Setting Ψ) (v : Test E) :
    ⟪action w (expOp E Ψ) v,v⟫ ≤ 2 * ‖v‖^2 := by
  rw [inner_rep,norm_squared,← integral_const_mul]
  refine integral_mono (integrable_rep _ _) ((norm_integrable v).const_mul _) (fun z => ?_)
  dsimp only
  rw [exp_acts w v z,real_inner_smul_left,real_inner_self_eq_norm_sq]
  rcases le_total |z.1| (1/4) with h|h
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    change timeFactor z.1 ≤ 2
    rw [timeFactor_eq h]
    have ht := mul_self_le_mul_self (abs_nonneg z.1) h
    rw [← sq,sq_abs] at ht
    exact (Real.exp_bound_div_one_sub_of_interval (sq_nonneg _) (by linarith)).trans
      ((div_le_iff₀ (by linarith)).mpr (by linarith))
  · rw [rep_zero _ z h,norm_zero]
    simp

theorem baseB_energy_lower (w : Setting Ψ) (v : Test E) :
    (s w)^2 * ‖v‖^2 ≤ ⟪action w (baseB E Ψ) v,v⟫ := by
  rw [inner_rep,norm_squared,← integral_const_mul]
  refine integral_mono ((norm_integrable v).const_mul _) (integrable_rep _ _) (fun z => ?_)
  dsimp only
  rw [B_acts w v z,real_inner_smul_left,real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg (timeFactor_nonneg _) (sq_nonneg _))) (sq_nonneg _)

theorem Binv_estimate (w : Setting Ψ) (v : Test E) :
    ‖action w (Binv E Ψ) v‖ ≤ ((s w)^2)⁻¹ * ‖v‖ := by
  have hs : 0 < s w := zero_lt_one.trans_le (s_one w)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,norm_squared,norm_squared,← integral_const_mul]
  refine integral_mono (norm_integrable _) ((norm_integrable v).const_mul _) (fun z => ?_)
  dsimp only
  rw [B_inv_acts w v z,norm_smul,Real.norm_of_nonneg
    (inv_nonneg.mpr (zero_le_one.trans (bb_ge w z))),mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_pow_left₀ (inv_nonneg.mpr (zero_le_one.trans (bb_ge w z)))
    (inv_anti₀ (by positivity)
      (le_add_of_nonneg_right (mul_nonneg (timeFactor_nonneg _) (sq_nonneg _)))) _

theorem action_power_le (w : Setting Ψ) (P : Family E Ψ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ v, ‖action w P v‖ ≤ r * ‖v‖) (l : ℕ) (v : Test E) :
    ‖action w (P ^ l) v‖ ≤ r ^ l * ‖v‖ := by
  induction l with
  | zero =>
    rw [pow_zero,pow_zero,one_mul,map_one]
    exact le_rfl
  | succ l ih =>
    rw [pow_succ',pow_succ',mul_assoc]
    change ‖action w P (action w (P^l) v)‖ ≤ _
    exact (h _).trans (mul_le_mul_of_nonneg_left ih hr)

theorem Binv_estimate_pow (w : Setting Ψ) (l : ℕ) (v : Test E) :
    ‖action w (Binv E Ψ ^ l) v‖ ≤ (((s w)^2)⁻¹)^l * ‖v‖ :=
  action_power_le w _ (by positivity) (Binv_estimate w) l v

end
end OnePatch.Angular.Calculus.Realization
