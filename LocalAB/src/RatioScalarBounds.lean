import RatioScalarMixed
import ScaleWeight

/-! Quantitative bounds on the scalar logarithmic derivatives. -/
namespace OnePatch.Angular.Calculus
open Real
noncomputable section
set_option maxHeartbeats 1200000

def ratioConstant : ℝ := 2 * exp (1/16)

theorem ratioConstant_one : 1 ≤ ratioConstant := by
  have := one_le_exp (show (0:ℝ) ≤ 1/16 by norm_num)
  unfold ratioConstant
  linarith

namespace Mode

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Mode E X)

def ratios := slopeR p.N p.κ p.s p.time p.η
def logSize := p.mass / p.freq ^ 2

omit [InnerProductSpace ℝ E] in
theorem logSize_pos : 0 < p.logSize := div_pos p.mass_pos (pow_pos p.freq_pos _)

omit [InnerProductSpace ℝ E] in
theorem ratios_log_bounds :
    |p.ratios.l₁| ≤ p.logSize ∧ |p.ratios.l₂| ≤ 2 * p.logSize ^ 2 ∧
    |p.ratios.l₃| ≤ 6 * p.logSize ^ 3 := by
  let r := p.ratios
  have hb : |r.b| ≤ p.logSize := by
    change |p.B⁻¹| ≤ p.mass / p.freq ^ 2
    rw [abs_of_pos (inv_pos.mpr p.B_pos), ← one_div]
    exact div_le_div₀ p.mass_pos.le p.mass_one (pow_pos p.freq_pos _) p.B_ge
  have ht : |r.t| ≤ p.logSize := by
    change |p.T⁻¹| ≤ p.mass / p.freq ^ 2
    rw [abs_of_pos (inv_pos.mpr p.T_pos), ← one_div]
    exact div_le_div₀ p.mass_pos.le p.mass_one (pow_pos p.freq_pos _) (p.B_ge.trans p.T_ge)
  have hm : |r.m * r.b| ≤ p.logSize := by
    change |p.mass * p.B⁻¹| ≤ p.mass / p.freq ^ 2
    rw [← div_eq_mul_inv, abs_of_pos (div_pos p.mass_pos p.B_pos)]
    exact div_le_div₀ p.mass_pos.le le_rfl (pow_pos p.freq_pos _) p.B_ge
  have hu : |r.u * r.t| ≤ p.logSize := by
    change |(p.N : ℝ) * p.κ / p.T * p.T⁻¹| ≤ p.mass / p.freq ^ 2
    have hk := p.gap
    have hp := p.T_pos
    rw [← div_eq_mul_inv, abs_of_nonneg (by positivity)]
    exact div_le_div₀ p.mass_pos.le (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8))
      (pow_pos p.freq_pos _) (p.B_ge.trans p.T_ge)
  have hpositive := p.logSize_pos
  have h2 : |r.m*r.b*r.b + r.u*r.t*r.b| ≤ 2 * p.logSize ^ 2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul (r.m*r.b), abs_mul (r.u*r.t), two_mul, sq]
    gcongr
  have h3 : |r.m*r.b*r.b*r.b + r.u*r.t*r.b*r.b + r.u*r.t*r.t*r.b| ≤
      3 * p.logSize ^ 3 := by
    rw [← add_mul, ← add_mul, abs_mul]
    apply (mul_le_mul (abs_add_le _ _) hb (abs_nonneg _) (by positivity)).trans
    rw [abs_mul (r.u * r.t)]
    calc
      _ ≤ (2 * p.logSize ^ 2 + p.logSize * p.logSize) * p.logSize := by gcongr
      _ = _ := by ring
  refine ⟨hm, ?_, ?_⟩
  · unfold Rational.l₂
    rw [abs_neg]
    exact h2
  · unfold Rational.l₃
    dsimp only
    exact (abs_add_le _ _).trans ((add_le_add h3 h3).trans_eq (by ring))

theorem slopeD_bound {i : E} (hi : ‖i‖ ≤ 1) :
    |slopeD p.time p.η i| ≤ ratioConstant * p.freq := by
  have hw : p.time ^ 2 ≤ 1/16 := by
    nlinarith [sq_abs p.time, mul_self_le_mul_self (abs_nonneg p.time) p.window]
  have hm := (abs_real_inner_le_norm p.η i).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hi).trans p.eta_le)
  unfold slopeD ratioConstant
  rw [abs_mul, abs_of_pos (exp_pos _), abs_mul, abs_of_pos zero_lt_two, mul_comm 2 (exp (1/16)), mul_assoc]
  exact mul_le_mul (exp_le_exp.mpr hw) (mul_le_mul_of_nonneg_left hm zero_le_two)
    (by positivity) (by positivity)

theorem slopeDD_bound {i j : E} (hi : ‖i‖ ≤ 1) (hj : ‖j‖ ≤ 1) :
    |slopeDD p.time i j| ≤ ratioConstant := by
  have hw : p.time ^ 2 ≤ 1/16 := by
    nlinarith [sq_abs p.time, mul_self_le_mul_self (abs_nonneg p.time) p.window]
  have hm := (abs_real_inner_le_norm i j).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hj).trans hi)
  unfold slopeDD ratioConstant
  rw [abs_mul, abs_of_pos (exp_pos _), abs_mul, abs_of_pos zero_lt_two, mul_comm]
  exact mul_le_mul (mul_le_of_le_one_right zero_le_two hm) (exp_le_exp.mpr hw)
    (by positivity) zero_le_two

end Mode
end
end OnePatch.Angular.Calculus
