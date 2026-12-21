import AngularUpgrade
/-! Polynomial moments on a fixed polystrip, uniform in the order of differentiation. -/

namespace OnePatch.Physical.Geometry.Contour
open Filter Set
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

variable {m p : ℕ} {ρ : ℝ}

abbrev Spectrum (m p : ℕ) := Frequencies m × Frequencies p

def frequencySize (q : Spectrum m p) : ℝ := taxicab q.1 + taxicab q.2

structure FourierControl (ρ : ℝ) (c : Spectrum m p → ℂ) : Prop where
  pos : 0 < ρ
  angle : ∃ C : ℝ, 0 ≤ C ∧ ∀ q, ‖c q‖ ≤ C * Real.exp (-ρ * taxicab q.2)
  base : ∀ j : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ q, ‖c q‖ * baseWeight q.1 ^ j ≤ D

variable {c : Spectrum m p → ℂ}

theorem FourierControl.interpolate (h : FourierControl ρ c) (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q,
      ‖c q‖ * baseWeight q.1 ^ j ≤ K * Real.exp (-(ρ/2) * taxicab q.2) := by
  obtain ⟨C,hC,H⟩ := h.angle
  obtain ⟨D,hD,G⟩ := h.base (j*2)
  refine ⟨Real.sqrt (C*D),Real.sqrt_nonneg _,fun q => ?_⟩
  have hb := baseWeight_pos q.1
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),sq (Real.exp _),← Real.exp_add,
    show -(ρ/2) * taxicab q.2 + -(ρ/2) * taxicab q.2 = -ρ * taxicab q.2 by ring]
  calc
    _ = ‖c q‖ * (‖c q‖ * baseWeight q.1 ^ (j * 2)) := by rw [pow_mul]; ring
    _ ≤ C * Real.exp (-ρ * taxicab q.2) * D :=
      mul_le_mul (H q) (G q) (by positivity) (by positivity)
    _ = _ := by ring

private theorem angle_poly_sum (p j : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable fun k : Frequencies p =>
      (1 + taxicab k) ^ j * Real.exp (-(2*a) * taxicab k) := by
  apply Summable.of_nonneg_of_le (fun k => by have := taxicab_nonneg k; positivity)
    _ ((strip_summable p ha).mul_left (Real.exp a * j.factorial / a ^ j))
  intro k
  have hk := taxicab_nonneg k
  have hp := Real.pow_div_factorial_le_exp (a * (1 + taxicab k)) (by positivity) j
  rw [mul_pow,div_le_iff₀ (by positivity),mul_add,mul_one,Real.exp_add] at hp
  apply (mul_le_mul_left (pow_pos ha j)).mp
  calc
    _ = a ^ j * (1 + taxicab k) ^ j * Real.exp (-(2*a) * taxicab k) := by ring
    _ ≤ Real.exp a * Real.exp (a * taxicab k) * j.factorial *
        Real.exp (-(2*a) * taxicab k) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = Real.exp a * j.factorial *
        (Real.exp (a * taxicab k) * Real.exp (-(2*a) * taxicab k)) := by ring
    _ = _ := by
      rw [← Real.exp_add,show a * taxicab k + -(2*a) * taxicab k = -a * taxicab k by ring]
      field_simp

theorem FourierControl.moments (h : FourierControl ρ c) (j : ℕ) :
    Summable fun q => Real.exp (ρ/4 * taxicab q.2) * frequencySize q ^ j * ‖c q‖ := by
  obtain ⟨K,hK,H⟩ := h.interpolate (j+2)
  have hs := (base_summable m).mul_of_nonneg
    (angle_poly_sum p j (a := ρ/8) (by have := h.pos; positivity))
    (fun _ => by positivity) (fun k => by have := taxicab_nonneg k; positivity)
  apply Summable.of_nonneg_of_le _ _ (hs.mul_left K)
  · intro q
    unfold frequencySize
    have := taxicab_nonneg q.1
    have := taxicab_nonneg q.2
    positivity
  intro q
  have hb := baseWeight_pos q.1
  have hk := taxicab_nonneg q.2
  have hn := taxicab_nonneg q.1
  have hu : frequencySize q ≤ baseWeight q.1 * (1+taxicab q.2) := by
    unfold frequencySize
    nlinarith [baseWeight_bound q.1]
  have hp := pow_le_pow_left₀ (show 0 ≤ frequencySize q by unfold frequencySize; positivity) hu j
  rw [mul_pow] at hp
  apply (mul_le_mul_left (pow_pos hb 2)).mp
  calc
    _ ≤ baseWeight q.1 ^ 2 * (Real.exp (ρ / 4 * taxicab q.2) *
        (baseWeight q.1 ^ j * (1+taxicab q.2) ^ j) * ‖c q‖) := by gcongr
    _ = (‖c q‖ * baseWeight q.1 ^ (j+2)) *
        (Real.exp (ρ/4 * taxicab q.2) * (1+taxicab q.2) ^ j) := by rw [pow_add]; ring
    _ ≤ K * Real.exp (-(ρ/2) * taxicab q.2) *
        (Real.exp (ρ/4 * taxicab q.2) * (1+taxicab q.2) ^ j) :=
          mul_le_mul_of_nonneg_right (H q) (by positivity)
    _ = K * (1+taxicab q.2) ^ j *
        (Real.exp (-(ρ/2) * taxicab q.2) * Real.exp (ρ/4 * taxicab q.2)) := by ring
    _ = _ := by
      rw [← Real.exp_add,show -(ρ/2) * taxicab q.2 + ρ/4 * taxicab q.2 =
        -(2*(ρ/8)) * taxicab q.2 by ring]
      field_simp
      ring

end
end OnePatch.Physical.Geometry.Contour
