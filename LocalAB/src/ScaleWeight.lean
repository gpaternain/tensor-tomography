import WeightRatios
import OpScale

/-! Scalar multipliers for the Fourier scale of §3. The base and slope
frequency spaces need not have the same dimension. The integer powers
are separated from the fixed half-power to make shifts exact. -/
namespace OnePatch.Angular.Calculus
open Real
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000

structure Mode (E X : Type*) where
  N : ℕ
  s : ℝ
  κ : ℝ
  time : ℝ
  η : E
  ξ : X
  count : 1 ≤ N
  large : 9 * (N : ℝ) ≤ s
  gap : 0 ≤ κ
  window : |time| ≤ 1/4

namespace Mode
variable {E X : Type*} [NormedAddCommGroup E] [NormedAddCommGroup X]
    (p : Mode E X)

def freq := lambda p.s p.η
def B := slopeB p.s p.time p.η
def T := p.B + p.κ
def mass := M p.N p.κ p.B
def bracket := √(1 + (‖p.ξ‖ / p.freq)^2)
def weight (b j t : ℤ) := √p.mass * p.mass^b * p.freq^j * p.bracket^t

omit [NormedAddCommGroup E] [NormedAddCommGroup X] in
theorem s_ge : 1 ≤ p.s := by
  have hn : 1 ≤ (p.N : ℝ) := by exact_mod_cast p.count
  linarith [p.large]

omit [NormedAddCommGroup X] in
theorem freq_ge : p.s ≤ p.freq :=
  le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

omit [NormedAddCommGroup X] in
theorem freq_one : 1 ≤ p.freq := p.s_ge.trans p.freq_ge

omit [NormedAddCommGroup X] in
theorem freq_pos : 0 < p.freq := zero_lt_one.trans_le p.freq_one

omit [NormedAddCommGroup X] in
theorem mass_ge : 8 ≤ p.mass :=
  (M_bounds p.N p.gap (slopeB_pos p.s_ge p.time p.η)).1

omit [NormedAddCommGroup X] in
theorem mass_one : 1 ≤ p.mass := le_trans (by norm_num) p.mass_ge

omit [NormedAddCommGroup X] in
theorem mass_pos : 0 < p.mass := zero_lt_one.trans_le p.mass_one

omit [NormedAddCommGroup X] in
theorem mass_le : p.mass ≤ 9 * p.N := by
  have hn : 1 ≤ (p.N : ℝ) := by exact_mod_cast p.count
  have h : p.mass ≤ 8 + p.N := (M_bounds p.N p.gap (slopeB_pos p.s_ge p.time p.η)).2
  linarith

omit [NormedAddCommGroup X] in
theorem mass_freq : p.mass ≤ p.freq := p.mass_le.trans (p.large.trans p.freq_ge)

theorem bracket_one : 1 ≤ p.bracket :=
  le_sqrt_of_sq_le (by rw [one_pow]; exact le_add_of_nonneg_right (sq_nonneg _))

theorem bracket_pos : 0 < p.bracket := zero_lt_one.trans_le p.bracket_one

theorem weight_pos (b j t : ℤ) : 0 < p.weight b j t := by
  have := p.mass_pos
  have := p.freq_pos
  have := p.bracket_pos
  unfold weight
  positivity

omit [NormedAddCommGroup X] in
theorem eta_le : ‖p.η‖ ≤ p.freq :=
  le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

theorem xi_le : ‖p.ξ‖ ≤ p.freq * p.bracket := by
  rw [mul_comm,← div_le_iff₀ p.freq_pos]
  exact le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)

omit [NormedAddCommGroup X] in
theorem freq_sq : p.freq^2 = p.s^2 + ‖p.η‖^2 := sq_sqrt (by positivity)

theorem bracket_sq : p.bracket^2 = 1 + (‖p.ξ‖ / p.freq)^2 := sq_sqrt (by positivity)

omit [NormedAddCommGroup X] in
theorem B_ge : p.freq^2 ≤ p.B := by
  rw [p.freq_sq]
  exact add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _) (one_le_exp (sq_nonneg _)))

omit [NormedAddCommGroup X] in
theorem B_pos : 0 < p.B := slopeB_pos p.s_ge _ _

omit [NormedAddCommGroup X] in
theorem T_ge : p.B ≤ p.T := le_add_of_nonneg_right p.gap

omit [NormedAddCommGroup X] in
theorem T_pos : 0 < p.T := p.B_pos.trans_le p.T_ge

omit [NormedAddCommGroup X] in
theorem B_le : p.B ≤ exp (1/16) * p.freq^2 := by
  have h : p.time^2 ≤ 1/16 := by
    nlinarith [sq_abs p.time,mul_self_le_mul_self (abs_nonneg p.time) p.window]
  rw [p.freq_sq,mul_add]
  exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) (one_le_exp (by norm_num)))
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr h) (sq_nonneg _))

variable (b j t : ℤ)

theorem shift_t : p.weight b j (t-1) * p.bracket = p.weight b j t := by
  unfold weight
  rw [mul_assoc _ (p.bracket ^ (t-1)),← zpow_add_one₀ p.bracket_pos.ne',sub_add_cancel]

theorem shift_j : p.weight b (j-1) t * p.freq = p.weight b j t := by
  unfold weight
  rw [mul_right_comm, mul_assoc _ (p.freq ^ (j-1)), ← zpow_add_one₀ p.freq_pos.ne',
    sub_add_cancel]

theorem shift_b : p.weight (b-1) j t * p.mass = p.weight b j t := by
  unfold weight
  rw [mul_right_comm, mul_right_comm _ (p.freq ^ j), mul_assoc _ (p.mass ^ (b-1)),
    ← zpow_add_one₀ p.mass_pos.ne',sub_add_cancel]

theorem base : p.weight b j (t-1) ≤ p.weight b j t :=
  (le_mul_of_one_le_right (p.weight_pos ..).le p.bracket_one).trans_eq (p.shift_t ..)

theorem freq_step : p.weight b (j-1) t ≤ p.weight b j t :=
  (le_mul_of_one_le_right (p.weight_pos ..).le p.freq_one).trans_eq (p.shift_j ..)

theorem mass_step : p.weight (b-1) j t ≤ p.weight b j t :=
  (le_mul_of_one_le_right (p.weight_pos ..).le p.mass_one).trans_eq (p.shift_b ..)

theorem ratio_eq : p.weight (b+1) (j-1) t = p.weight b j t * (p.mass / p.freq) := by
  rw [← p.shift_j b j t,← p.shift_b (b+1) (j-1) t,add_sub_cancel_right]
  have h := p.freq_pos
  field_simp
  ring

theorem ratio : p.weight (b+1) (j-1) t ≤ p.weight b j t := by
  rw [p.ratio_eq]
  exact mul_le_of_le_one_right (p.weight_pos ..).le
    ((div_le_one p.freq_pos).mpr p.mass_freq)

theorem ratio_small : p.weight (b+1) (j-1) t ≤ (9 * p.N / p.s) * p.weight b j t := by
  rw [p.ratio_eq,mul_comm (9 * (p.N:ℝ) / p.s)]
  exact mul_le_mul_of_nonneg_left
    (div_le_div₀ (by positivity) p.mass_le (zero_lt_one.trans_le p.s_ge) p.freq_ge)
    (p.weight_pos ..).le

/-- The energy index is exactly the density of the two energy summands. -/
theorem energy : p.weight 0 0 1 ^ 2 =
    p.mass + p.mass * p.freq⁻¹^2 * ‖p.ξ‖^2 := by
  simp only [weight,zpow_zero,zpow_one,mul_one,mul_pow,sq_sqrt p.mass_pos.le,p.bracket_sq]
  rw [div_eq_mul_inv,mul_pow]
  ring

end Mode
end
end OnePatch.Angular.Calculus
