import RatioScalarPower

/-! Pointwise action of the three normalized mixed derivatives on the
Fourier scale. This step also retains any base frequency weight. -/
namespace OnePatch.Angular.Calculus.Mode
noncomputable section
set_option maxHeartbeats 1200000

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Mode E X)

def q₁ (i : E) :=
  let w : E → ℝ := slopeW p.N p.κ p.s p.time
  lineDeriv ℝ w p.η i / w p.η

def q₂ (i j : E) :=
  let w : E → ℝ := slopeW p.N p.κ p.s p.time
  lineDeriv ℝ (fun y => lineDeriv ℝ w y i) p.η j / w p.η

def q₃ (i j k : E) :=
  let w : E → ℝ := slopeW p.N p.κ p.s p.time
  lineDeriv ℝ (fun z => lineDeriv ℝ (fun y => lineDeriv ℝ w y i) z j) p.η k / w p.η

variable [NormedAddCommGroup X] (b d t : ℤ)

omit [InnerProductSpace ℝ E] in
private theorem scale_q {a C : ℝ} (h : |a| ≤ C * (p.mass / p.freq)) :
    p.weight (b-1) (d-(-1)) t * |a| ≤ C * p.weight b d t := by
  apply (mul_le_mul_of_nonneg_left h (p.weight_pos ..).le).trans_eq
  rw [mul_left_comm, ← p.ratio_eq]
  simp

theorem ratio_weights (i j k : E) (hi : ‖i‖ ≤ 1) (hj : ‖j‖ ≤ 1) (hk : ‖k‖ ≤ 1) :
    p.weight (b-1) (d-(-1)) t * |p.q₁ i| ≤ ratioConstant * p.weight b d t ∧
    p.weight (b-1) (d-(-1)) t * |p.q₂ i j| ≤ (4 * ratioConstant ^ 2) * p.weight b d t ∧
    p.weight (b-1) (d-(-1)) t * |p.q₃ i j k| ≤ (22 * ratioConstant ^ 3) * p.weight b d t := by
  obtain ⟨h₁,h₂,h₃⟩ := p.ratio_power i j k hi hj hk
  have hp : 0 ≤ p.mass / p.freq := (div_pos p.mass_pos p.freq_pos).le
  have hq : p.mass / p.freq ≤ 1 := (div_le_one p.freq_pos).mpr p.mass_freq
  have hc : 0 ≤ ratioConstant := zero_le_one.trans ratioConstant_one
  refine ⟨p.scale_q b d t h₁, p.scale_q b d t (h₂.trans ?_), p.scale_q b d t (h₃.trans ?_)⟩
  · rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hp hq (by decide)) (by positivity)
  · rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hp hq (by decide)) (by positivity)

end
end OnePatch.Angular.Calculus.Mode
