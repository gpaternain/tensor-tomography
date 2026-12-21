import RGaussTaylor

/-! Two Gaussian bounds and a uniform Lipschitz estimate for the normalized
average of the tangent minorants. -/

open MeasureTheory MeasureTheory.Measure Filter Module Real Set
open scoped RealInnerProductSpace

namespace OnePatch.Packets
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


private theorem diff_exp (u v b r : ℝ) (hu : u ≤ -2 * r) (hv : v ≤ -2 * r)
    (hd : |u-v| ≤ b * r) (hb : 0 ≤ b) :
    |exp u - exp v| ≤ b * exp (-r) := by
  have aux (x y : ℝ) (hx : x ≤ -2 * r) (hxy : x-y ≤ b * r) :
      exp x - exp y ≤ b * exp (-r) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (exp_pos x).le
    rw [← Real.exp_add, sub_add_cancel] at h
    calc
      exp x - exp y ≤ (x-y) * exp x := by linarith
      _ ≤ b * r * exp x := mul_le_mul_of_nonneg_right hxy (exp_pos _).le
      _ ≤ b * exp r * exp (-2*r) := mul_le_mul
        (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp r]) hb)
        (Real.exp_le_exp.mpr hx) (exp_pos _).le (by positivity)
      _ = b * exp (-r) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
  exact abs_le.mpr ⟨by linarith [aux v u hv (by linarith)], aux u v hu hd₂⟩

def density (ψ : E → ℝ) (a : E → E) (C N : ℝ) (x y : E) : ℝ :=
  exp (N * (tangent C (ψ y) (a y) y x - ψ x))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def prefactor (ψ : E → ℝ) (a : E → E) (C N : ℝ) (x : E) : ℝ :=
  √N ^ finrank ℝ E * ∫ y, density ψ a C N x y

theorem bell_mass {N B : ℝ} (hN : 0 < N) (hB : 0 < B) (x : E) :
    √N ^ finrank ℝ E * (∫ y, bell (N*B) x y) = √(π/B) ^ finrank ℝ E := by
  rw [← integral_add_right_eq_self (μ := volume) (bell (N*B) x) x]
  simp only [bell, add_sub_cancel_right]
  rw [gaussian_mass (mul_pos hN hB), ← mul_pow, ← Real.sqrt_mul hN.le]
  congr 2
  field_simp
  ring

namespace SlopeCutoff
variable {ψ : E → ℝ} {a : E → E} {C M L N : ℝ} (h : SlopeCutoff ψ a C M L)
include h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sandwich (hN : 0 < N) (x y : E) :
    bell (N*(C+M)) x y ≤ density ψ a C N x y ∧
    density ψ a C N x y ≤ bell N x y := by
  simp only [bell, density, Real.exp_le_exp, norm_sub_rev y x]
  obtain ⟨hl,hu⟩ := h.minorant y x
  constructor
  · linarith [mul_le_mul_of_nonneg_left hl hN.le]
  · linarith [mul_le_mul_of_nonneg_left hu hN.le, mul_nonneg hN.le (sq_nonneg ‖x-y‖)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem density_continuous (N : ℝ) (x : E) : Continuous (density ψ a C N x) := by
  have := h.continuous
  have := h.continuous_grad
  unfold density tangent
  fun_prop

theorem density_integrable (hN : 0 < N) (x : E) : Integrable (density ψ a C N x) := by
  refine (bell_integrable hN x).mono' (h.density_continuous N x).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ density ψ a C N x y from (exp_pos _).le)]
  exact (h.sandwich hN x y).2

theorem prefactor_bounds (hN : 0 < N) (x : E) :
    √(π/(C+M)) ^ finrank ℝ E ≤ prefactor ψ a C N x ∧
      prefactor ψ a C N x ≤ √π ^ finrank ℝ E := by
  have hp := add_pos_of_pos_of_nonneg h.pos h.hM
  have hu := bell_mass hN zero_lt_one x
  rw [mul_one, div_one] at hu
  rw [← bell_mass hN hp x, ← hu, prefactor]
  have hi := h.density_integrable hN x
  exact ⟨mul_le_mul_of_nonneg_left
    (integral_mono (bell_integrable (mul_pos hN hp) x) hi
      (fun y => (h.sandwich hN x y).1)) (by positivity),
    mul_le_mul_of_nonneg_left (integral_mono hi (bell_integrable hN x)
      (fun y => (h.sandwich hN x y).2)) (by positivity)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem density_shift (hN : 0 < N) (x y D : E) :
    |density ψ a C N (x+D) (y+D) - density ψ a C N x y| ≤ L * ‖D‖ * bell N x y := by
  unfold density bell
  rw [norm_sub_rev y x, neg_mul]
  apply diff_exp
  · have hp := (h.minorant (y+D) (x+D)).2
    rw [add_sub_add_right_eq_sub] at hp
    linarith [mul_le_mul_of_nonneg_left hp hN.le]
  · linarith [mul_le_mul_of_nonneg_left (h.minorant y x).2 hN.le]
  · rw [← mul_sub, abs_mul, abs_of_pos hN]
    linarith [mul_le_mul_of_nonneg_left (h.translated y x D) hN.le]
  · exact mul_nonneg h.hL (norm_nonneg _)

theorem prefactor_lip (hN : 0 < N) (x z : E) :
    ‖prefactor ψ a C N z - prefactor ψ a C N x‖ ≤
      (L * √π ^ finrank ℝ E) * ‖z-x‖ := by
  let D := z - x
  have hz : x + D = z := add_sub_cancel _ _
  let u := fun y => density ψ a C N z (y+D)
  let v := density ψ a C N x
  have hi : Integrable u := (h.density_integrable hN z).comp_add_right D
  have hj : Integrable v := h.density_integrable hN x
  have he : ∫ y, u y = ∫ y, density ψ a C N z y :=
    integral_add_right_eq_self (density ψ a C N z) D
  have ht : ‖∫ y, u y - v y‖ ≤ ∫ y, L * ‖D‖ * bell N x y := by
    refine norm_integral_le_of_norm_le ((bell_integrable hN x).const_mul _)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    simpa only [hz] using h.density_shift hN x y D
  rw [integral_sub hi hj, he, integral_const_mul] at ht
  have hu := bell_mass hN zero_lt_one x
  rw [mul_one, div_one] at hu
  unfold prefactor
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_
  rw [← hu]
  unfold D
  ring

end SlopeCutoff
end
end OnePatch.Packets
