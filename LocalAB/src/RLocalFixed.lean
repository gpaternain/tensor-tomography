import RLocalPatch
import RInverseL2

/-! With fixed input f the growth hypothesis on the complementary B⁸ term
in filter_patch follows from the near bound and a single fixed profile. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 180000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*} (w : Setting Ψ)


theorem B_eighth (f : Test E) :
    ‖action w ((baseB E Ψ)^8) f‖ ≤ (w.N:ℝ)^16 * ‖times (profile_temp w.A) f‖ := by
  apply rep_norm_le _ _ (by positivity)
  intro z _
  have hn : (1:ℝ) ≤ w.N := by exact_mod_cast w.count
  have hb := zero_lt_one.trans_le (bb_ge w z)
  have he : bb w z ≤ (w.N:ℝ)^2 * (w.A^2 + timeFactor z.1 * ‖z.2.2‖^2) := by
    rw [bb,s,mul_pow,mul_add,mul_comm (w.A^2)]
    exact add_le_add le_rfl (le_mul_of_one_le_left
      (mul_nonneg (timeFactor_nonneg _) (sq_nonneg _)) (one_le_pow₀ hn))
  rw [(B_acts.pow 8) w f z,rep_times,norm_smul,norm_smul,← mul_assoc]
  dsimp only
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Real.norm_of_nonneg (by positivity),profile,Real.norm_of_nonneg (by positivity)]
  refine (pow_le_pow_left₀ hb.le he 8).trans_eq ?_
  rw [mul_pow,← pow_mul]

theorem fixed_complement (u f : Test E) {P : ℝ}
    (hu : ‖action w ((baseB E Ψ)^8) u‖ ≤ P * (w.N:ℝ)^16) :
    ‖action w ((baseB E Ψ)^8) (f-u)‖ ≤
    (‖times (profile_temp w.A) f‖ + P) * (w.N:ℝ)^16 := by
  have hf := (B_eighth w f).trans_eq (mul_comm _ _)
  rw [map_sub,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hf hu)
end
end OnePatch.Angular.Calculus.Realization
