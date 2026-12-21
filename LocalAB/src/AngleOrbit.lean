import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! A Banach-valued complex contour shift for a periodic orbit. -/

namespace OnePatch.Physical.Geometry.Contour
open Filter Set
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

open Real
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

def orbitCoefficient (g : ℂ → W) (n : ℤ) : W :=
  (2*π : ℝ)⁻¹ • (∫ t in (0 : ℝ)..2*π, Complex.exp (-(n : ℂ)*Complex.I*t) • g t)

theorem periodic_orbit_decay {ρ C : ℝ} (hρ : 0 < ρ) {g : ℂ → W}
    (hd : ∀ z : ℂ, |z.im| ≤ ρ → DifferentiableAt ℂ g z)
    (hp : ∀ z : ℂ, g (z+2*π) = g z)
    (hc : ∀ z : ℂ, |z.im| ≤ ρ → ‖g z‖ ≤ C) (n : ℤ) :
    ‖orbitCoefficient g n‖ ≤ C * Real.exp (-ρ * n) := by
  let F : ℂ → W := fun z => Complex.exp (-(n : ℂ)*Complex.I*z) • g z
  have hper (z : ℂ) : F (z+2*π) = F z := by
    unfold F
    rw [hp,mul_add,Complex.exp_add,
      show -(n : ℂ) * Complex.I * (2*π) = ((-n : ℤ) : ℂ) * (2*π*Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I,mul_one]
  have heq : (∫ t in (0 : ℝ)..2*π, F t) =
      ∫ t in (0 : ℝ)..2*π, F (t + ↑(-ρ) * Complex.I) := by
    have hd' := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      F 0 ⟨2*π,-ρ⟩ (by
        intro z hz
        have hi : z.im ∈ Set.uIcc 0 (-ρ) := hz.2
        rw [Set.uIcc_of_ge (by linarith : -ρ ≤ 0)] at hi
        apply DifferentiableAt.differentiableWithinAt
        exact (show DifferentiableAt ℂ (fun z => Complex.exp (-(n : ℂ)*Complex.I*z)) z
          by fun_prop).smul (hd z (abs_le.mpr ⟨hi.1,hi.2.trans hρ.le⟩)))
    have hs (t : ℝ) : F (↑(2*π : ℝ) + t*Complex.I) = F (t*Complex.I) := by
      rw [add_comm,Complex.ofReal_mul,Complex.ofReal_ofNat,hper]
    simp only [Complex.zero_re,Complex.zero_im,Complex.ofReal_zero,zero_mul,add_zero,zero_add,hs,
      add_sub_cancel_right,sub_eq_zero] at hd'
    exact hd'
  have hb (t : ℝ) :
      ‖F (t + ↑(-ρ) * Complex.I)‖ ≤ C * Real.exp (-ρ * n) := by
    have he : (-(n : ℂ) * Complex.I * (t + ↑(-ρ) * Complex.I)).re = -ρ * n := by
      simp [Complex.mul_re,Complex.mul_im]
      ring
    unfold F
    rw [norm_smul,Complex.norm_exp,he,mul_comm]
    exact mul_le_mul_of_nonneg_right (hc _ (by simp [abs_of_pos hρ])) (Real.exp_pos _).le
  change ‖(2*π : ℝ)⁻¹ • (∫ t in (0 : ℝ)..2*π, F t)‖ ≤ _
  have hπ : 0 < 2 * π := by positivity
  rw [heq,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hπ).le]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 2*π) (fun t _ => hb t)
  rw [sub_zero,abs_of_pos hπ,mul_comm (C * _)] at hi
  exact (mul_le_mul_of_nonneg_left hi (inv_pos.mpr hπ).le).trans_eq
    (inv_mul_cancel_left₀ hπ.ne' _)

end
end OnePatch.Physical.Geometry.Contour
