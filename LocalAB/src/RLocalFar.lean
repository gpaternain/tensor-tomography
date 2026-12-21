import RLocalEstimate

/-! The off-support term only needs a commutator estimate at order zero.
Move the polynomial B⁸ to the right before conjugating the filter. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 180000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*} (w : Setting Ψ)

variable (E Ψ) in
def ratioOp : Family E Ψ := baseB E Ψ * Tinv E Ψ

theorem ratio_acts : Acts (ratioOp E Ψ) (fun w z => bb w z / tt w z) :=
  (B_acts.mul T_inv_acts).congr (fun _ _ => (div_eq_mul_inv _ _).symm)

theorem filter_right (u : Test E) :
    action w (filterOp E Ψ) u =
      action w ((ratioOp E Ψ)^w.N) (action w ((baseB E Ψ)^8) u) := by
  apply test_ext
  intro z
  rw [filter_acts w u z,(ratio_acts.pow w.N) w _ z,
      (B_acts.pow 8) w u z,smul_smul,mul_comm]
  rfl

theorem ratio_resolvent (u : Test E) :
    action w (ratioOp E Ψ) u = u - gap w • action w (Tinv E Ψ) u := by
  apply test_ext
  intro z
  rw [ratio_acts w u z,map_sub,SchwartzMap.sub_apply,map_smul,SchwartzMap.smul_apply,
    T_inv_acts w u z,smul_smul]
  have ht := zero_lt_one.trans_le (tt_ge w z)
  have he : bb w z / tt w z = 1 - gap w * (tt w z)⁻¹ := by
    field_simp
    unfold tt
    ring
  dsimp only
  rw [he,sub_smul,one_smul]

theorem baseT_Tinv (u : Test E) : action w (baseT E Ψ) (action w (Tinv E Ψ) u) = u := by
  apply test_ext
  intro z
  rw [T_acts w _ z,T_inv_acts w u z,smul_smul,
    mul_inv_cancel₀ (zero_lt_one.trans_le (tt_ge w z)).ne',one_smul]

theorem Tinv_baseT (u : Test E) : action w (Tinv E Ψ) (action w (baseT E Ψ) u) = u := by
  apply test_ext
  intro z
  rw [T_inv_acts w _ z,T_acts w u z,smul_smul,
    inv_mul_cancel₀ (zero_lt_one.trans_le (tt_ge w z)).ne',one_smul]

/-- The only first-order estimate needed from the auxiliary weight. -/
def SmallCommutator (W : Family E Ψ) : Prop :=
  ∀ u, ‖action w (baseT E Ψ) (action w W u) - action w W (action w (baseT E Ψ) u)‖ ≤
    1/2 * ‖action w (baseT E Ψ) (action w W u)‖

variable {w} {W : Family E Ψ}

theorem SmallCommutator.gain (h : SmallCommutator w W) (v : Test E) :
    gap w * ‖action w W (action w (Tinv E Ψ) v)‖ ≤ 2 * ‖action w W v‖ := by
  let u := action w (Tinv E Ψ) v
  let y := action w W u
  have ha := h u
  have hb : action w (baseT E Ψ) u = v := baseT_Tinv w v
  rw [hb] at ha
  have he : ‖action w (baseT E Ψ) y‖ ≤ 2 * ‖action w W v‖ := by
    have ht := norm_sub_norm_le (action w (baseT E Ψ) y) (action w W v)
    change ‖action w (baseT E Ψ) y - action w W v‖ ≤ 1/2 * ‖action w (baseT E Ψ) y‖ at ha
    linarith only [ht,ha]
  have hs := zero_lt_one.trans_le (s_one w)
  have hc := Tinv_power_cost w (action w (baseT E Ψ) y) 1
  rw [pow_one,pow_one,Tinv_baseT,le_inv_mul_iff₀ (by positivity)] at hc
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg y)) (hc.trans he)
  unfold gap
  linarith only [sq_nonneg (s w)]

theorem SmallCommutator.ratio (h : SmallCommutator w W) (v : Test E) :
    ‖action w W (action w (ratioOp E Ψ) v)‖ ≤ 3 * ‖action w W v‖ := by
  rw [ratio_resolvent,map_sub,show action w W (gap w • action w (Tinv E Ψ) v) =
    gap w • action w W (action w (Tinv E Ψ) v) from map_smul (W w).val.1 _ _]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (gap_nonneg w)]
  linarith only [h.gain v]

theorem SmallCommutator.powers (h : SmallCommutator w W) (v : Test E) (n : ℕ) :
    ‖action w W (action w ((ratioOp E Ψ)^n) v)‖ ≤ 3^n * ‖action w W v‖ := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_mul]; exact le_rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_assoc]
    exact (h.ratio _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

end
end OnePatch.Angular.Calculus.Realization
