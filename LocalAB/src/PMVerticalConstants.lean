import PMVertical

/-! Constants in the coefficient class. The scalar time multipliers
only need a bound on the closed time slab. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Real
open scoped RealInnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6400

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*}

variable (E Ψ)

theorem Acts.vertical_bounded {P : Family E Ψ} {a : Setting Ψ → Phase E → ℝ}
    {d : ℕ} {K : ℝ} (h : Acts P a) (hk : 0 ≤ K)
    (ha : ∀ w z, |z.1| ≤ 1/4 → |a w z| ≤ K * s w ^ d) :
    Vertical (scale E Ψ) d 0 P := by
  intro b j
  refine ⟨K,hk,Eventually.of_forall fun w v => ?_⟩
  have hs := zero_lt_one.trans_le (s_one w)
  change ‖(fourier E Ψ).lift w b (j-d) 0 (action w P v)‖ ≤
    K * w.radius^0 * ‖(fourier E Ψ).lift w b j 0 v‖
  rw [pow_zero,mul_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((fourier E Ψ).scale_power physical_matched w b j v d) hk)
  rw [← mul_assoc]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(fourier E Ψ).lift_norm w b (j-d) 0 (action w P v),
    (fourier E Ψ).lift_norm w b (j-d) 0 v] with z he he'
  rw [he,he',mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ ((modeAt w z).weight_pos ..).le
  change ‖rep (action w P v) z‖ ≤ K * s w^d * ‖rep v z‖
  rw [h w v z,norm_smul,Real.norm_eq_abs]
  rcases le_total |z.1| (1/4) with hz | hz
  · exact mul_le_mul_of_nonneg_right (ha w z hz) (norm_nonneg _)
  · simp only [rep_zero v z hz,norm_zero,mul_zero,le_refl]

theorem vertical_clock : Vertical (scale E Ψ) 0 0 (clockOp E Ψ) := by
  refine Acts.vertical_bounded E Ψ (d := 0) clock_acts (by norm_num : (0:ℝ) ≤ 1/4) ?_
  intro _ _ h
  simpa only [pow_zero,mul_one] using h

theorem vertical_exp : Vertical (scale E Ψ) 0 0 (expOp E Ψ) := by
  refine Acts.vertical_bounded E Ψ (d := 0) exp_acts (exp_pos 1).le ?_
  intro _ z h
  rw [abs_of_nonneg (timeFactor_nonneg _),timeFactor_eq h,pow_zero,mul_one,Real.exp_le_exp]
  nlinarith [sq_abs z.1,abs_nonneg z.1]

theorem vertical_half : Vertical (scale E Ψ) 0 0 (constantFamily (fun _ => 1/2)) := by
  refine Acts.vertical_bounded E Ψ (d := 0) (constant_acts _) (by norm_num : (0:ℝ) ≤ 1/2) ?_
  intro _ _ _
  norm_num [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]

theorem vertical_scaleSq :
    Vertical (scale E Ψ) 2 0 (constantFamily (fun w => s w ^ 2)) := by
  refine Acts.vertical_bounded E Ψ (d := 2) (constant_acts _) zero_le_one ?_
  intro _ _ _
  rw [abs_of_nonneg (sq_nonneg _),one_mul]

theorem vertical_gap :
    Vertical (scale E Ψ) 2 0 (constantFamily gap) := by
  refine Acts.vertical_bounded E Ψ (d := 2) (constant_acts _)
    (by norm_num : (0:ℝ) ≤ 16^2 - 1) ?_
  intro w _ _
  rw [abs_of_nonneg (gap_nonneg w)]
  exact le_rfl

end
end OnePatch.Angular.Calculus.Realization
