import AngleOrbit
/-! Averaging over translated periodic orbits commutes with contour displacement. -/

namespace OnePatch.Physical.Geometry.Contour
open Filter Set
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

open Real MeasureTheory
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

theorem orbit_average_decay {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] (μ : Measure X)
    [IsProbabilityMeasure μ] {ρ C : ℝ} (hρ : 0 < ρ) (g : X → ℂ → W)
    (hg : Continuous (fun y : X × ℝ => g y.1 y.2))
    (hd : ∀ x, ∀ z : ℂ, |z.im| ≤ ρ → DifferentiableAt ℂ (g x) z)
    (hp : ∀ x, ∀ z : ℂ, g x (z+2*π) = g x z)
    (hc : ∀ x, ∀ z : ℂ, |z.im| ≤ ρ → ‖g x z‖ ≤ C) (n : ℤ)
    (a : W) (hav : ∀ t : ℝ, (∫ x, Complex.exp (-(n : ℂ)*Complex.I*t) • g x t ∂μ) = a) :
    ‖a‖ ≤ C * Real.exp (-ρ * n) := by
  let f := fun (x : X) (t : ℝ) => Complex.exp (-(n : ℂ)*Complex.I*t) • g x t
  have hf : Continuous (Function.uncurry f) :=
    (show Continuous fun y : X × ℝ => Complex.exp (-(n : ℂ)*Complex.I*y.2)
      by fun_prop).smul hg
  have hi : Integrable (Function.uncurry f) (μ.prod (volume.restrict (Ioc 0 (2*π)))) := by
    apply (integrable_const C).mono' hf.aestronglyMeasurable
    refine Eventually.of_forall fun y => ?_
    change ‖Complex.exp (-(n : ℂ)*Complex.I*y.2) • g y.1 y.2‖ ≤ C
    simpa [norm_smul,Complex.norm_exp,Complex.mul_re,Complex.mul_im] using
      hc y.1 (y.2 : ℂ) (by simpa using hρ.le)
  have hπ : 0 < 2 * π := by positivity
  have he : (∫ x, orbitCoefficient (g x) n ∂μ) = a := by
    change (∫ x, (2*π : ℝ)⁻¹ • (∫ t in (0 : ℝ)..2*π, f x t) ∂μ) = a
    simp_rw [intervalIntegral.integral_of_le hπ.le]
    rw [integral_smul,integral_integral_swap hi,← intervalIntegral.integral_of_le hπ.le]
    have ha : ∀ t, (∫ x, f x t ∂μ) = a := hav
    simp_rw [ha]
    rw [intervalIntegral.integral_const,sub_zero,inv_smul_smul₀ hπ.ne']
  rw [← he]
  have hb := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => orbitCoefficient (g x) n)
    (Eventually.of_forall fun x => periodic_orbit_decay hρ (hd x) (hp x) (hc x) n)
  simpa [Measure.real] using hb

end
end OnePatch.Physical.Geometry.Contour
