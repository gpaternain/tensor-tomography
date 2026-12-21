import RatioScalarBounds

/-! Bounds in powers of the small ratio M/λ for the three quotients. -/
namespace OnePatch.Angular.Calculus
noncomputable section
set_option maxHeartbeats 1200000

private theorem abs_mul_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a*b| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem abs_add_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a+b| ≤ A+B := (abs_add_le _ _).trans (add_le_add ha hb)

theorem rational_power_bounds {r : Rational ℝ} {L d : ℝ}
    (h₁ : |r.l₁| ≤ L) (h₂ : |r.l₂| ≤ 2 * L ^ 2) (h₃ : |r.l₃| ≤ 6 * L ^ 3)
    {i j k ij ik jk : ℝ} (hi : |i| ≤ d) (hj : |j| ≤ d) (hk : |k| ≤ d)
    (hij : |ij| ≤ L * d^2) (hik : |ik| ≤ L * d^2) (hjk : |jk| ≤ L * d^2) :
    |r.first i| ≤ L * d ∧ |r.second i j ij| ≤ 4 * (L*d)^2 ∧
    |r.third i j k ij ik jk| ≤ 22 * (L*d)^3 := by
  have a := abs_add_bound (abs_mul_bound h₁ h₁) h₂
  have b := abs_mul_bound h₁ h₂
  have c := abs_add_bound (abs_add_bound b b) b
  have e := abs_add_bound (abs_add_bound (abs_mul_bound (abs_mul_bound h₁ h₁) h₁) c) h₃
  have f := abs_add_bound (abs_add_bound (abs_mul_bound hij hk)
    (abs_mul_bound hik hj)) (abs_mul_bound hjk hi)
  refine ⟨abs_mul_bound h₁ hi, ?_, ?_⟩
  · exact (abs_add_bound (abs_mul_bound (abs_mul_bound a hi) hj)
      (abs_mul_bound h₁ hij)).trans_eq (by ring)
  · exact (abs_add_bound (abs_mul_bound (abs_mul_bound (abs_mul_bound e hi) hj) hk)
      (abs_mul_bound a f)).trans_eq (by ring)

namespace Mode
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Mode E X)

theorem ratio_power (i j k : E) (hi : ‖i‖ ≤ 1) (hj : ‖j‖ ≤ 1) (hk : ‖k‖ ≤ 1) :
    let w : E → ℝ := slopeW p.N p.κ p.s p.time
    let q := ratioConstant * (p.mass / p.freq)
    |lineDeriv ℝ w p.η i / w p.η| ≤ q ∧
    |lineDeriv ℝ (fun y => lineDeriv ℝ w y i) p.η j / w p.η| ≤ 4 * q ^ 2 ∧
    |lineDeriv ℝ (fun z => lineDeriv ℝ (fun y => lineDeriv ℝ w y i) z j) p.η k /
        w p.η| ≤ 22 * q ^ 3 := by
  have he : p.logSize * (ratioConstant * p.freq) = ratioConstant * (p.mass / p.freq) := by
    have := p.freq_pos
    unfold logSize
    field_simp
    ring
  have hh : ratioConstant ≤ p.logSize * (ratioConstant * p.freq)^2 := by
    have hf := p.freq_pos
    have hm := p.mass_one
    have hc := ratioConstant_one
    calc
      _ ≤ p.mass * ratioConstant ^ 2 := by
        exact (le_self_pow₀ hc (by decide : (2:ℕ) ≠ 0)).trans
          (le_mul_of_one_le_left (sq_nonneg _) hm)
      _ = _ := by
        unfold logSize
        field_simp
        ring
  obtain ⟨a,b,c⟩ := p.ratios_log_bounds
  have h := rational_power_bounds a b c (p.slopeD_bound hi) (p.slopeD_bound hj)
    (p.slopeD_bound hk) ((p.slopeDD_bound hi hj).trans hh) ((p.slopeDD_bound hi hk).trans hh)
    ((p.slopeDD_bound hj hk).trans hh)
  rw [he] at h
  obtain ⟨h₁,h₂,h₃⟩ := slopeW_quotients p.N p.time p.gap p.s_ge p.η i j k
  dsimp only
  rw [h₁,h₂,h₃]
  exact h

end Mode
end
end OnePatch.Angular.Calculus
