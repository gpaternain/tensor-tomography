import RGaussInverse

/-! The contribution of centres off the cutoff set equals the entire
constant-profile Gaussian average minus its restriction to that set. -/

open MeasureTheory MeasureTheory.Measure Filter Module Real Set
open scoped RealInnerProductSpace

namespace OnePatch.Packets
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ψ : E → ℝ} {a : E → E} {C M L N : ℝ} (h : SlopeCutoff ψ a C M L)

def packetMean (S : Set E) (ψ : E → ℝ) (a : E → E) (C N : ℝ) (x : E) : ℂ :=
  ∫ y in S, weight N C (ψ y) (a y) y x

def attenuate (ψ : E → ℝ) (N : ℝ) (f : E → ℂ) (x : E) : ℂ :=
  (exp (N * ψ x) : ℂ) * f x

def corrected (ψ : E → ℝ) (a : E → E) (C N : ℝ) (f : E → ℂ) (x : E) : ℂ :=
  (prefactor ψ a C N x : ℂ) * attenuate ψ N f x

theorem tail_split {S : Set E} {u v : E → ℂ}
    (hu : Integrable u) (hv : Integrable v) (he : ∀ x, x ∉ S → u x = v x) :
    (∫ x, u x) = ((∫ x in S, u x) - (∫ x in S, v x)) + (∫ x, v x) := by
  have hh := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
    (f := fun x => u x - v x) (s := S) (fun x hx => sub_eq_zero.mpr (he x hx))
  rw [integral_sub hu hv, integral_sub hu.integrableOn hv.integrableOn] at hh
  rw [hh, sub_add_cancel]

namespace SlopeCutoff
include h

theorem weight_slope (hN : 0 < N) (x : E) :
    Integrable (fun y => weight N C (ψ y) (a y) y x) ∧
    ((prefactor ψ a C N x : ℂ) * (exp (N * ψ x) : ℂ)) =
      ((√N ^ finrank ℝ E : ℝ) : ℂ) * ∫ y, weight N C (ψ y) (a y) y x := by
  have he : (fun y => weight N C (ψ y) (a y) y x) =
      (fun y => ((density ψ a C N x y * exp (N * ψ x) : ℝ) : ℂ)) := by
    funext y
    rw [weight, density, ← Real.exp_add, mul_sub, sub_add_cancel]
  rw [he]
  refine ⟨((h.density_integrable hN x).mul_const _).ofReal, ?_⟩
  rw [integral_complex_ofReal, integral_mul_const, prefactor, Complex.ofReal_mul,
    Complex.ofReal_mul, mul_assoc]

theorem split_mean (hN : 0 < N) {S : Set E}
    (he : ∀ y, y ∉ S → ψ y = -10 ∧ a y = 0) (f : E → ℂ) (x : E) :
    corrected ψ a C N f x =
      ((√N ^ finrank ℝ E : ℝ) : ℂ) *
        (packetMean S ψ a C N x * f x -
          packetMean S (fun _ => -10) (fun _ => 0) C N x * f x) +
      ((exp (-10*N) * √(π/C) ^ finrank ℝ E : ℝ) : ℂ) * f x := by
  let v := fun y : E => weight N C (-10) 0 y x
  have hv : v = fun y => ((exp (-10*N) * bell (N*C) x y : ℝ) : ℂ) := by
    funext y
    unfold v weight tangent bell
    rw [inner_zero_left, add_zero, ← Real.exp_add, norm_sub_rev y x]
    congr 2
    ring
  have hi : Integrable v := by
    rw [hv]
    exact ((bell_integrable (mul_pos hN h.pos) x).const_mul _).ofReal
  have hmean : ((√N ^ finrank ℝ E : ℝ) : ℂ) * ∫ y, v y =
      ((exp (-10*N) * √(π/C) ^ finrank ℝ E : ℝ) : ℂ) := by
    rw [hv, integral_complex_ofReal, integral_const_mul, ← Complex.ofReal_mul,
      ← bell_mass hN h.pos x, mul_left_comm]
  obtain ⟨hj,hz⟩ := h.weight_slope hN x
  have hs := tail_split (S := S) hj hi (fun y hy => by
    obtain ⟨hp,hq⟩ := he y hy
    rw [hp,hq])
  unfold corrected attenuate packetMean
  rw [← mul_assoc, hz, hs, ← hmean]
  unfold v
  ring

end SlopeCutoff
end
end OnePatch.Packets
