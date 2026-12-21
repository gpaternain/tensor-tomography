import Directions

/-!
Two translations complexified separately at fixed β. First apply the
barrier in the second variable for real values of the first variable.
Cauchy's estimate followed by a second barrier gives every radial order.
-/
namespace OnePatch.TwoVariables
open Metric Real Set
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {F : ℂ → ℂ → H} {r h B d : ℝ}

def slope (F : ℂ → ℂ → H) (z : ℂ) := deriv (F z) 0

/-- F z t translates r by z and U_i by t. No bounds are assumed on
any derivatives. The hypothesis on slope is complex differentiability. -/
theorem mixed_jet (j : ℕ) (hh : 0 < h) (hs : h ≤ r) (hd : 0 ≤ d) (hb : 0 ≤ B)
    (ht : ∀ z ∈ closedBall (0:ℂ) r, DifferentiableOn ℂ (F z) (closedBall 0 r))
    (hz : DifferentiableOn ℂ (slope F) (closedBall 0 r))
    (diam : ∀ z ∈ closedBall (0:ℂ) r, z.im = 0 →
      ∀ t ∈ closedBall (0:ℂ) r, t.im = 0 → ‖F z t‖ ≤ B)
    (big : ∀ z ∈ closedBall (0:ℂ) r, ∀ t ∈ closedBall (0:ℂ) r, ‖F z t‖ ≤ B * exp (d/h)) :
    h^(j+1) * ‖iteratedDeriv j (slope F) 0‖ ≤
      (2:ℝ)^(j*(j+1)/2) * (B * exp (6*d/r)) := by
  have hr := hh.trans_le hs
  have sub : closedBall (0:ℂ) h ⊆ closedBall 0 r := closedBall_subset_closedBall hs
  have est (z : ℂ) (h₁ : z ∈ closedBall (0:ℂ) r) (b : ℝ)
      (hw : ∀ t ∈ sphere (0:ℂ) h, ‖F z t‖ ≤ b) :
      ‖slope F z‖ ≤ b/h :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hh
      ((ht z h₁).diffContOnCl_ball sub) hw
  have real_est (z : ℂ) (h₁ : z ∈ closedBall (0:ℂ) r) (hi : z.im = 0) :
      ‖slope F z‖ ≤ B * exp (3*d/r) / h := by
    apply est z h₁
    intro t h₂
    have he := Strip.propagation hr hh hd hb (ht z h₁) (diam z h₁ hi) (big z h₁)
      (sub (sphere_subset_closedBall h₂))
    rw [mem_sphere,dist_zero_right] at h₂
    rwa [h₂,div_self hh.ne',mul_one] at he
  have disc_est (z : ℂ) (h₁ : z ∈ closedBall (0:ℂ) r) :
      ‖slope F z‖ ≤ B * exp (3*d/r) / h * exp (d/h) := by
    have he := est z h₁ (B * exp (d/h)) (fun t h₂ => big z h₁ t (sub (sphere_subset_closedBall h₂)))
    apply he.trans
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hb (Real.one_le_exp_iff.mpr (by positivity))) (by positivity)) hh.le
  have he := Strip.scaled_jet j hr hh hs hd (by positivity) hz real_est disc_est
  calc
    _ = (h^j * ‖iteratedDeriv j (slope F) 0‖) * h := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right he hh.le).trans_eq (by
      rw [show 6*d/r = 3*d/r + 3*d/r by ring,exp_add]
      field_simp
      rw [mul_assoc])

end
end OnePatch.TwoVariables
