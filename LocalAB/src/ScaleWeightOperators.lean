import ScaleWeightL2
import ScaleWeightBounds
import BasicLetters

/-! The hypotheses below concern only the unweighted action on the
Fourier side. All weighted operator inequalities follow from them. -/
namespace OnePatch.Angular.Calculus.FourierData
open MeasureTheory Filter Real
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000

variable {Ω D E X α R : Type*} [AddCommGroup D] [Ring R]
    [NormedAddCommGroup E] [NormedAddCommGroup X] [MeasurableSpace α]
    {F : FourierData Ω D E X α} {act : Ω → R →+* AddMonoid.End D}
    (along : Filter Ω) (size : Ω → ℝ) (small : Tendsto size along (nhds 0))
    (pos : ∀ ω, 0 ≤ size ω) {P : R}

theorem bound_dq (h : F.Dominated act P (fun p => ‖p.η‖)) :
    Bound (F.scale along act size small pos) (dGrade 0) P := by
  apply F.multiplier along act size small pos h zero_le_one
  intro p b j t
  simpa using p.dq b j t

theorem bound_dx (h : F.Dominated act P (fun p => ‖p.ξ‖)) :
    Bound (F.scale along act size small pos) (dGrade 1) P := by
  apply F.multiplier along act size small pos h zero_le_one
  intro p b j t
  simpa using p.dx b j t

theorem bound_s (h : F.Dominated act P Mode.s) :
    Bound (F.scale along act size small pos) (cGrade 1 0) P := by
  apply F.multiplier along act size small pos h zero_le_one
  intro p b j t
  simpa using p.scale b j t

theorem bound_mass (h : F.Dominated act P Mode.mass) :
    Bound (F.scale along act size small pos) mass P := by
  apply F.multiplier along act size small pos h zero_le_one
  intro p b j t
  simpa using (p.shift_b b j t).le

theorem bound_B (h : F.Dominated act P Mode.B) :
    Bound (F.scale along act size small pos) denom P := by
  apply F.multiplier along act size small pos h (exp_pos (1/16)).le
  intro p b j t
  simpa using p.B_bound b j t

theorem bound_B_inv (h : F.Dominated act P (fun p => p.B⁻¹)) :
    Bound (F.scale along act size small pos) resol P := by
  apply F.multiplier along act size small pos h zero_le_one
  intro p b j t
  simpa using p.inv_B b j t

theorem bound_T_inv (h : F.Dominated act P (fun p => p.T⁻¹)) :
    Bound (F.scale along act size small pos) resol P := by
  apply F.multiplier along act size small pos h zero_le_one
  intro p b j t
  simpa using p.inv_T b j t

theorem bound_weighted_T_inv (h : F.Dominated act P (fun p => p.N * p.κ / p.T)) :
    Bound (F.scale along act size small pos) mass P := by
  apply F.multiplier along act size small pos h zero_le_one
  intro p b j t
  simpa using p.weighted_inv_T b j t

/-- An exact real Fourier multiplier gives the required domination. -/
theorem of_real {k : Mode E X → ℝ} (hk : ∀ p, 0 ≤ k p)
    (h : ∀ ω v, ∀ᵐ z ∂F.μ, F.data ω (act ω P v) z = k (F.mode ω z) • F.data ω v z) :
    F.Dominated act P k := by
  intro ω v
  filter_upwards [h ω v] with z hz
  rw [hz,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hk _)]

end
end OnePatch.Angular.Calculus.FourierData
