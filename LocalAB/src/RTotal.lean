import RBand
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

open OnePatch.Packets
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*} (w : Setting Ψ)

/-- A fixed moment suffices for all orders N. -/
def profile (A : ℝ) (z : Phase E) := (A^2 + timeFactor z.1 * ‖z.2.2‖^2)^8

omit [FiniteDimensional ℝ E] [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem profile_temp (A : ℝ) : HasTemperateGrowth (profile A (E := E)) :=
  temp_pow (temp_add (HasTemperateGrowth.const _)
    (temp_mul (timeFactor_temp (timeProj (E := E))) (temp_normSq (etaProj (E := E))))) 8

omit [FiniteDimensional ℝ E] [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] [InnerProductSpace ℝ E] in
theorem filter_growth (z : Phase E) :
    |spectral w z| ≤ (w.N:ℝ)^16 * |profile w.A z| := by
  have hb := zero_lt_one.trans_le (bb_ge w z)
  have ht := zero_lt_one.trans_le (tt_ge w z)
  have hpos := gap_nonneg w
  have h : bb w z / tt w z ≤ 1 := (div_le_one ht).mpr (le_add_of_nonneg_right hpos)
  have hn : (1:ℝ) ≤ w.N := by exact_mod_cast w.count
  have he : bb w z ≤ (w.N:ℝ)^2 * (w.A^2 + timeFactor z.1 * ‖z.2.2‖^2) := by
    rw [bb,s,mul_pow,mul_add,mul_comm (w.A^2)]
    exact add_le_add le_rfl (le_mul_of_one_le_left
      (mul_nonneg (timeFactor_nonneg _) (sq_nonneg _)) (one_le_pow₀ hn))
  change |(bb w z)^8 * (bb w z / tt w z)^w.N| ≤ _
  rw [abs_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (div_nonneg hb.le ht.le) h)).trans ?_
  apply (pow_le_pow_left₀ hb.le he 8).trans
  rw [mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)

theorem filter_total (u : Test E) :
    ‖action w (filterOp E Ψ) u‖ ^ 2 ≤ ‖times (profile_temp w.A) u‖^2 * (w.N:ℝ)^32 := by
  rw [norm_squared,norm_squared,← integral_mul_const]
  apply integral_mono (norm_integrable _) ((norm_integrable _).mul_const _)
  intro z
  dsimp only
  rw [filter_acts w u,rep_times,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  calc
    _ ≤ ((w.N:ℝ)^16 * |profile w.A z| * ‖rep u z‖)^2 := by
      gcongr
      exact filter_growth w z
    _ = _ := by ring

def fixedCost (A : ℝ) (u : Test E) :=
  (bareConstant A)^2 * ‖u‖^2 + ‖times (profile_temp A) u‖^2

theorem fixed_cost (u : Test E) :
    let v := action w (filterOp E Ψ) u
    0 ≤ fixedCost w.A u ∧
    (∫ z : Phase E, if ‖z.2.2‖ ≤ 4*s w then ‖rep v z‖ ^ 2 else 0) ≤
      fixedCost w.A u * (1/16)^w.N ∧
    ‖v‖^2 ≤ fixedCost w.A u * (w.N:ℝ)^32 := by
  unfold fixedCost
  exact ⟨by positivity, (filter_low w u).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)),
    (filter_total w u).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (by positivity))⟩

end
end OnePatch.Angular.Calculus.Realization
