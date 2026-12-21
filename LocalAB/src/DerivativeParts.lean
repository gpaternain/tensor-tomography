import TestByParts
import SliceBound

/-! Repeated integration by parts for the bilinear contour pairing.
The derivative on the test has scalar i⁻¹ and the derivative on the
unknown has scalar i. No complex conjugation is taken in this pairing. -/
namespace OnePatch.Physical.Geometry.Frequency
open MeasureTheory Set Complex
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {O : Set E} {g u : E × ℝ → ℂ}

def radial (j : ℕ) (u : E × ℝ → ℂ) (p : E × ℝ) :=
  (deriv^[j] (fun t => u (p.1,t))) p.2

theorem radial_first (hu : ContDiff ℝ ∞ u) :
    radial 1 u = fun p => fderiv ℝ u p (0,1) := by
  funext p
  have h : HasDerivAt (fun t => (p.1,t)) (0,1) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' p.2)
  exact (((contDiff_infty_iff_fderiv.mp hu).1 p).hasFDerivAt.comp_hasDerivAt p.2 h).deriv

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem radial_succ (j : ℕ) (u : E × ℝ → ℂ) : radial (j+1) u = radial 1 (radial j u) := by
  funext p
  rw [radial,Function.iterate_succ_apply']
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem radial_succ' (j : ℕ) (u : E × ℝ → ℂ) : radial (j+1) u = radial j (radial 1 u) := by
  funext p
  rw [radial,Function.iterate_succ_apply]
  rfl

theorem radial_contDiff (hu : ContDiff ℝ ∞ u) (j : ℕ) : ContDiff ℝ ∞ (radial j u) := by
  induction j with
  | zero => exact hu
  | succ j ih =>
    rw [radial_succ,radial_first ih]
    exact (contDiff_infty_iff_fderiv.mp ih).2.clm_apply contDiff_const

theorem radial_smooth (hu : ContDiff ℝ ∞ u) (j : ℕ) :
    ContDiff ℝ ∞ (fun p : E × ℝ => I ^ j * (deriv^[j] (fun t => u (p.1,t))) p.2) :=
  contDiff_const.mul (radial_contDiff hu j)

theorem radial_test (hg : Transport.Test (O ×ˢ univ) g) (j : ℕ) :
    Transport.Test (O ×ˢ univ) (radial j g) := by
  induction j with
  | zero => exact hg
  | succ j ih =>
    rw [radial_succ]
    exact slice_vertical ih

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (m : Measure E) [m.IsAddHaarMeasure]

theorem radial_pair (ho : IsOpen O) (hg : Transport.Test (O ×ˢ univ) g)
    (hu : ContDiff ℝ ∞ u) (j : ℕ) :
    (∫ p, radial j g p * u p ∂((m.restrict O).prod volume)) =
      (-1:ℂ)^j * (∫ p, g p * radial j u p ∂((m.restrict O).prod volume)) := by
  induction j generalizing u with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ j ih =>
    rw [radial_succ,radial_first (radial_contDiff hg.1 j),
      parts m ho (radial_test hg j) hu (0,1)]
    simp only [mul_neg,integral_neg]
    simp_rw [← show ∀ p, radial 1 u p = fderiv ℝ u p (0,1) from congrFun (radial_first hu)]
    rw [ih (radial_contDiff hu 1),radial_succ' j u,pow_succ]
    ring

theorem radial_parts (ho : IsOpen O) (hg : Transport.Test (O ×ˢ univ) g)
    (hu : ContDiff ℝ ∞ u) (j : ℕ) :
    (∫ p, (I ^ j)⁻¹ * (deriv^[j] (fun t => g (p.1,t))) p.2 * u p
      ∂((m.restrict O).prod volume)) =
      ∫ p, g p * (I ^ j * (deriv^[j] (fun t => u (p.1,t))) p.2)
        ∂((m.restrict O).prod volume) := by
  change (∫ p, (I ^ j)⁻¹ * radial j g p * u p ∂((m.restrict O).prod volume)) =
    ∫ p, g p * (I ^ j * radial j u p) ∂((m.restrict O).prod volume)
  simp_rw [mul_assoc (I^j)⁻¹,mul_left_comm (g _) (I^j)]
  rw [integral_const_mul,integral_const_mul (I^j),radial_pair m ho hg hu,← mul_assoc,
    ← inv_pow,← mul_pow,inv_I,neg_mul_neg,mul_one]

end
end OnePatch.Physical.Geometry.Frequency
