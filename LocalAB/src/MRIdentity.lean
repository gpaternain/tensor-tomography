import MRDefs
import MRContract

/-! The double zero at the low-frequency value of the ratio multiplier
gives an exact second-order recurrence with a fixed differentiated input. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*} (w : Setting Ψ)

theorem residue_input (w' : Setting Ψ) (v : Test E) :
    fixedDerivative w v = fixedDerivative w' v := by
  unfold fixedDerivative
  apply test_ext
  intro z
  rw [((exp_acts.pow 2).mul (qLap_acts.pow 2)) w v z,
    ((exp_acts.pow 2).mul (qLap_acts.pow 2)) w' v z]

theorem scaledEight_bound (v : Test E) :
    ‖scaledEight w v‖ ≤ upper w.A v * (w.N:ℝ)^16 := by
  rw [scaledEight]
  have hc : 1 ≤ 256*s w^2 :=
    (one_le_pow₀ (s_one w)).trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
  rw [upper,mul_comm _ ((w.N:ℝ)^16)]
  refine le_trans ?_ (B_eighth w v)
  generalize action w ((baseB E Ψ)^8) v = u
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hc)) (inv_le_one_of_one_le₀ hc)

theorem residue_bound (v : Test E) :
    ‖residue w v‖ ≤ upper w.A (fixedDerivative w v) * (w.N:ℝ)^16 := by
  rw [residue_eq]
  exact scaledEight_bound w (fixedDerivative w v)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem ratio_shift (z : Phase E) :
    bb w z / tt w z - 1/256 =
      (1 - bb w z / tt w z) * (256*s w^2)⁻¹ * (timeFactor z.1 * ‖z.2.2‖^2) := by
  have hs := zero_lt_one.trans_le (s_one w)
  have ht := zero_lt_one.trans_le (tt_ge w z)
  field_simp
  unfold tt bb gap
  ring

private theorem recurrence_scalar (r b c a l : ℝ) (k : ℕ)
    (h : r - 1/256 = (1-r)*c*(a*l)) :
    r^(k+2) * b^8 = 2/256 * (r^(k+1) * b^8) - (1/256)^2 * (r^k * b^8)
      + (1-r)^2 * r^k * (c^2 * (b^8 * (a^2 * l^2))) := by
  calc
    _ = 2/256 * (r^(k+1) * b^8) - (1/256)^2 * (r^k * b^8)
      + (r-1/256)^2 * r^k * b^8 := by ring
    _ = _ := by rw [h]; ring

private theorem rep_fixedDerivative (v : Test E) (z : Phase E) :
    rep (fixedDerivative w v) z = (timeFactor z.1^2 * (‖z.2.2‖^2)^2) • rep v z :=
  ((exp_acts.pow 2).mul (qLap_acts.pow 2)) w v z

private theorem rep_scaledEight (v : Test E) (z : Phase E) :
    rep (scaledEight w v) z = (((256*s w^2)⁻¹)^2 * bb w z^8) • rep v z := by
  rw [scaledEight,map_smul,SchwartzMap.smul_apply,(B_acts.pow 8) w v z,smul_smul]

private theorem rep_residue (v : Test E) (z : Phase E) :
    rep (residue w v) z =
      (((256*s w^2)⁻¹)^2 * (bb w z^8 * (timeFactor z.1^2 * (‖z.2.2‖^2)^2))) • rep v z := by
  rw [residue_eq,rep_scaledEight,rep_fixedDerivative]
  simp only [smul_smul,mul_assoc]

private theorem rep_iterateRatio (v : Test E) (k : ℕ) (z : Phase E) :
    rep (iterateRatio w v k) z = ((bb w z / tt w z)^k * bb w z^8) • rep v z := by
  rw [iterateRatio,(ratio_acts.pow k) w _ z,(B_acts.pow 8) w v z,smul_smul]

private theorem rep_remainder (v : Test E) (k : ℕ) (z : Phase E) :
    rep (defect w k v) z =
      ((1-bb w z / tt w z)^2 * (bb w z / tt w z)^k) • rep v z :=
  by rw [defect,act_pair,((Acts.one.sub ratio_acts).pow 2) w _ z,(ratio_acts.pow k) w v z,smul_smul]

theorem ratio_identity (v : Test E) (k : ℕ) :
    iterateRatio w v (k+2) = ((2:ℝ)/256) • iterateRatio w v (k+1)
      - ((1:ℝ)/256)^2 • iterateRatio w v k +
      defect w k (residue w v) := by
  apply test_ext
  intro z
  have hrep (a b c : Test E) (p q : ℝ) :
      rep (p • a - q • b + c) z = p • rep a z - q • rep b z + rep c z := by
    rw [map_add,SchwartzMap.add_apply,map_sub,SchwartzMap.sub_apply,
      map_smul,SchwartzMap.smul_apply,map_smul,SchwartzMap.smul_apply]
  rw [hrep,rep_iterateRatio,rep_iterateRatio,rep_iterateRatio,rep_remainder,rep_residue]
  simp only [smul_smul,← sub_smul,← add_smul]
  exact congrArg (fun c : ℝ => c • rep v z)
    (recurrence_scalar _ _ _ _ _ k (ratio_shift w z))

end
end OnePatch.Angular.Calculus.Realization
