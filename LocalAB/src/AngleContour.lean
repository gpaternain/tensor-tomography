import AngleDiagonal
/-! Exponential decay of angular coefficients from a bounded, periodic,
Banach-valued extension. The measure is a normalized average on a real
fundamental domain, with the real translation identity supplied separately. -/

namespace OnePatch.Physical.Geometry.Contour
open Filter Set
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

open Real MeasureTheory
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  {m p : ℕ} {ρ C : ℝ}

def angularCoefficient (μ : Measure (Fin p → ℝ)) (g : (Fin p → ℂ) → W)
    (k : Frequencies p) : W := ∫ x, angularIntegrand g k x ∂μ

structure AngularAverage (μ : Measure (Fin p → ℝ)) (g : (Fin p → ℂ) → W)
    (ρ C : ℝ) : Prop where
  width : 0 < ρ
  bound : 0 ≤ C
  regular : ∀ z : Fin p → ℂ, (∀ i, |(z i).im| ≤ ρ) → DifferentiableAt ℂ g z
  bounded : ∀ z : Fin p → ℂ, (∀ i, |(z i).im| ≤ ρ) → ‖g z‖ ≤ C
  periodic : ∀ (z : Fin p → ℂ) (j : Frequencies p),
    g (fun i => z i + (j i : ℂ) * (2*π)) = g z
  translated : ∀ (k : Frequencies p) (t : ℝ),
    (∫ x, angularIntegrand g k (realShift k t x) ∂μ) = angularCoefficient μ g k

variable {μ : Measure (Fin p → ℝ)} [IsProbabilityMeasure μ] {g : (Fin p → ℂ) → W}

theorem AngularAverage.decay (h : AngularAverage μ g ρ C) (k : Frequencies p) :
    ‖angularCoefficient μ g k‖ ≤ C * Real.exp (-ρ * taxicab k) := by
  let f : (Fin p → ℝ) → ℂ → W := fun x z =>
    Complex.exp (-angularPhase k (realAngles x)) • g (orbitLine k x z)
  rw [← orbitLength_cast]
  apply orbit_average_decay μ h.width f
  · have hc : Continuous (fun y : (Fin p → ℝ) × ℝ => g (orbitLine k y.1 y.2)) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      exact (h.regular _ (orbitLine_strip k y.1 (z := y.2)
        (by simpa using h.width.le))).continuousAt.comp
          (f := fun z : (Fin p → ℝ) × ℝ => orbitLine k z.1 z.2)
          (show ContinuousAt (fun z : (Fin p → ℝ) × ℝ => orbitLine k z.1 z.2) y
            by unfold orbitLine; fun_prop)
    exact (show Continuous (fun y : (Fin p → ℝ) × ℝ =>
      Complex.exp (-angularPhase k (realAngles y.1))) by unfold realAngles; fun_prop).smul hc
  · intro x z hz
    have hor : DifferentiableAt ℂ (orbitLine k x) z := by unfold orbitLine; fun_prop
    exact (h.regular _ (orbitLine_strip k x hz)).comp z hor |>.const_smul _
  · intro x z
    unfold f
    rw [orbitLine_periodic]
    exact congrArg (_ • ·) (h.periodic (orbitLine k x z) (fun i => (k i).sign))
  · intro x z hz
    have he : (angularPhase k (realAngles x)).re = 0 := by
      simp [angularPhase_apply,realAngles,Complex.re_sum,Complex.mul_re,Complex.mul_im]
    unfold f
    rw [norm_smul,Complex.norm_exp,Complex.neg_re,he,neg_zero,Real.exp_zero,one_mul]
    exact h.bounded _ (orbitLine_strip k x hz)
  intro t
  unfold f
  simp_rw [← angularIntegrand_shift g k _ t]
  exact h.translated k t

theorem AngularAverage.control (h : AngularAverage μ g ρ C) (c : Spectrum m p → ℂ)
    (hbase : ∀ j : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ q, ‖c q‖ * baseWeight q.1 ^ j ≤ D)
    (hsample : ∀ q, ‖c q‖ ≤ ‖angularCoefficient μ g q.2‖) :
    FourierControl ρ c :=
  ⟨h.width, ⟨C,h.bound,fun q => (hsample q).trans (h.decay q.2)⟩, hbase⟩

end
end OnePatch.Physical.Geometry.Contour
