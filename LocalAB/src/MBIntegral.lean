import MBPhase

/-! Absolute convergence on real arguments and growth on complex polydiscs. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Set OnePatch.Physical.Geometry.Contour
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

variable {p : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {f : (Fin p → ℝ) → H} {R : ℝ}

/-- Fourier synthesis with the negative phase. On a real argument this
only needs an integrable density. Complex arguments require more decay. -/
def bandIntegral (f : (Fin p → ℝ) → H) (z : Fin p → ℂ) : H :=
  ∫ η, Complex.exp (bandPhase η z) • f η

theorem band_measurable (hf : Integrable f) (z : Fin p → ℂ) :
    AEStronglyMeasurable (fun η => Complex.exp (bandPhase η z) • f η) volume :=
  (Complex.continuous_exp.comp
    (bandPhase_cont.clm_apply (continuous_const (y := z)))).aestronglyMeasurable.smul
      hf.aestronglyMeasurable

theorem band_real_unit (η x : Fin p → ℝ) :
    ‖Complex.exp (bandPhase η (realAngles x))‖ = 1 := by
  simp [Complex.norm_exp, bandPhase_real]

theorem band_real_integrable (hf : Integrable f) (x : Fin p → ℝ) :
    Integrable (fun η => Complex.exp (bandPhase η (realAngles x)) • f η) := by
  refine hf.norm.mono' (band_measurable hf _) (Eventually.of_forall fun η => ?_)
  simp only [norm_smul, band_real_unit, one_mul, le_refl]

theorem band_bound (hs : ∀ η, R < ‖η‖ → f η = 0)
    {r : ℝ} {z : Fin p → ℂ} (hz : ‖z‖ ≤ r) (η : Fin p → ℝ) :
    ‖Complex.exp (bandPhase η z) • f η‖ ≤ ‖f η‖ * Real.exp ((p : ℝ) * R * r) := by
  by_cases hη : ‖η‖ ≤ R
  · rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (bandPhase_growth hη hz) (norm_nonneg _)
  · simp [hs η (lt_of_not_ge hη)]

theorem band_integrable (hf : Integrable f) (hs : ∀ η, R < ‖η‖ → f η = 0)
    (z : Fin p → ℂ) : Integrable (fun η => Complex.exp (bandPhase η z) • f η) :=
  (hf.norm.mul_const _).mono' (band_measurable hf z)
    (Eventually.of_forall (band_bound hs (le_refl ‖z‖)))

theorem band_growth (_hR : 0 ≤ R) (hf : Integrable f) (hs : ∀ η, R < ‖η‖ → f η = 0)
    {r : ℝ} {z : Fin p → ℂ} (hz : ‖z‖ ≤ r) :
    ‖bandIntegral f z‖ ≤ (∫ η, ‖f η‖) * Real.exp ((p : ℝ) * R * r) := by
  unfold bandIntegral
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (hf.norm.mul_const _)
    (Eventually.of_forall (band_bound hs hz))

end
end OnePatch.Midpoint
