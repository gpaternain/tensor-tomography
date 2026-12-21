import ScaleWeightDual

/-! The vertical subscale agrees with the convolution weights, and
the positive base index has exactly the principal energy density. -/
namespace OnePatch.Angular.Calculus
open MeasureTheory Filter Real
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

variable {Ω D E X α : Type*} [AddCommGroup D]
    [NormedAddCommGroup E] [NormedAddCommGroup X] [MeasurableSpace α]

theorem Mode.vertical (p : Mode E X) (b j : ℤ) :
    p.weight b j 0 = slopeWeight p.N p.κ p.s p.time ((b:ℝ) + 1/2) (j:ℝ) p.η := by
  change _ = p.mass ^ ((b:ℝ) + 1/2) * p.freq ^ (j:ℝ)
  rw [Mode.weight,zpow_zero,mul_one,sqrt_eq_rpow,rpow_add p.mass_pos,
    rpow_intCast,rpow_intCast,mul_comm (p.mass ^ b)]

namespace FourierData

variable (F : FourierData Ω D E X α)

theorem norm_squared (ω : Ω) (b j t : ℤ) (v : D) :
    ‖F.lift ω b j t v‖ ^ 2 =
      ∫ z, (F.mode ω z).weight b j t ^ 2 * ‖F.data ω v z‖ ^ 2 ∂F.μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [F.lift_norm ω b j t v] with z hz
  rw [real_inner_self_eq_norm_sq,hz,mul_pow]

theorem energy (ω : Ω) (v : D) :
    ‖F.lift ω 0 0 1 v‖ ^ 2 =
      ∫ z, let p := F.mode ω z
           (p.mass + p.mass * p.freq⁻¹^2 * ‖p.ξ‖^2) * ‖F.data ω v z‖ ^ 2 ∂F.μ := by
  rw [F.norm_squared]
  simp_rw [Mode.energy]

theorem vertical (ω : Ω) (b j : ℤ) (v : D) :
    ‖F.lift ω b j 0 v‖ ^ 2 =
      ∫ z, let p := F.mode ω z
           ‖slopeWeight p.N p.κ p.s p.time ((b:ℝ) + 1/2) (j:ℝ) p.η • F.data ω v z‖ ^ 2 ∂F.μ := by
  rw [F.norm_squared]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [← Mode.vertical,norm_smul,Real.norm_eq_abs,abs_of_pos ((F.mode ω z).weight_pos ..),mul_pow]

/-- One way to realize the approximation requirement is invariance
of the Fourier test space under multiplication by squared weights. -/
theorem approx_of_square
    (h : ∀ ω b j t v, ∃ u, ∀ᵐ z ∂F.μ,
      F.data ω u z = (F.mode ω z).weight b j t ^ 2 • F.data ω v z) : F.Approx := by
  intro ω b j t _ _ v
  obtain ⟨u,hu⟩ := h ω b j t v
  apply subset_closure
  refine ⟨u,?_⟩
  apply Lp.ext
  filter_upwards [(F.mem ω b j t v).coeFn_toLp,
    (F.mem ω (-1-b) (-j) (-t) u).coeFn_toLp,hu] with z hv hz he
  refine hz.trans (Eq.trans ?_ hv.symm)
  rw [he,smul_smul,sq,← mul_assoc,mul_comm ((F.mode ω z).weight (-1-b) (-j) (-t)) ((F.mode ω z).weight b j t),
    Mode.dual,one_mul]

end FourierData
end
end OnePatch.Angular.Calculus
