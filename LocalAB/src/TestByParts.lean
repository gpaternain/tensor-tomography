import FreqWeak
import TestDomain

/-! The compactly supported test absorbs all support conditions in the
frequency integration by parts. Its extension and every directional
derivative vanish off the test domain. -/
namespace OnePatch.Physical.Geometry.Frequency
open MeasureTheory Set
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {O : Set E} {g u : E × ℝ → ℂ}

theorem test_dv (hg : Transport.Test (O ×ˢ univ) g) (v : E × ℝ) :
    Transport.Test (O ×ˢ univ) (fun p => fderiv ℝ g p v) := by
  obtain ⟨hd,K,hsub,hK,hz⟩ := hg
  refine ⟨Concrete.partial_smooth hd v,K,hsub,hK,?_⟩
  have h : Transport.Test K g := ⟨hd,K,Subset.rfl,hK,hz⟩
  intro p hp
  change fderiv ℝ g p v = 0
  rw [h.deriv_zero hp]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem parts (m : Measure E) [m.IsAddHaarMeasure] (_ho : IsOpen O)
    (hg : Transport.Test (O ×ˢ univ) g) (hu : ContDiff ℝ ∞ u) (v : E × ℝ) :
    (∫ p, fderiv ℝ g p v * u p ∂((m.restrict O).prod volume)) =
      ∫ p, g p * (- fderiv ℝ u p v) ∂((m.restrict O).prod volume) := by
  have hd := test_dv hg v
  have hi : Integrable (fun p => fderiv ℝ g p v * u p) (m.prod volume) :=
    (hd.1.continuous.mul hu.continuous).integrable_of_hasCompactSupport hd.compact.mul_right
  have hj : Integrable (fun p => g p * fderiv ℝ u p v) (m.prod volume) :=
    (hg.1.continuous.mul (Concrete.partial_smooth hu v).continuous).integrable_of_hasCompactSupport
      hg.compact.mul_right
  have hk : Integrable (fun p => g p * u p) (m.prod volume) :=
    (hg.1.continuous.mul hu.continuous).integrable_of_hasCompactSupport hg.compact.mul_right
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi hj hk
    (Concrete.diff_of_smooth hg.1) (Concrete.diff_of_smooth hu)
  rw [Measure.restrict_prod_eq_prod_univ]
  simp only [mul_neg,integral_neg]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by
        exact mul_eq_zero_of_left (hd.zero hp) _),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by
        exact mul_eq_zero_of_left (hg.zero hp) _),h,neg_neg]

end
end OnePatch.Physical.Geometry.Frequency
