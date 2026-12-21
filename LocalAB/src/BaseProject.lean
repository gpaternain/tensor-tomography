import CircleData
import Detect
import Mathlib.MeasureTheory.Integral.Prod

/-! Pairing a bounded continuous base profile with a compactly supported test
commutes with the contour transform. Absolute integrability of the resulting
base-frequency integrand suffices for the exchange of the two integrals. -/
namespace OnePatch.Physical.Geometry
open MeasureTheory Set
open scoped BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {O : Set E} (m : Measure E) [m.IsAddHaarMeasure]
    (g : E → ℂ) (hg : Transport.Test O g)

def project : (E →ᵇ ℂ) →L[ℂ] ℂ := by
  have hi (f : E →ᵇ ℂ) : Integrable (fun x => g x * f x) (m.restrict O) :=
    ((hg.1.continuous.mul f.continuous).integrable_of_hasCompactSupport
      hg.compact.mul_right : Integrable _ m).integrableOn
  let P : (E →ᵇ ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x in O, g x * f x ∂m
      map_add' := by
        intro f k
        change (∫ x in O, g x * (f x + k x) ∂m) = _
        simp only [mul_add]
        exact integral_add (hi f) (hi k)
      map_smul' := by
        intro a f
        change (∫ x in O, g x * (a * f x) ∂m) = a * (∫ x in O, g x * f x ∂m)
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_left_comm _ _ _) }
  apply P.mkContinuous (∫ x in O, ‖g x‖ ∂m)
  intro f
  have hnorm : Integrable (fun x => ‖g x‖) (m.restrict O) :=
    (hg.1.continuous.integrable_of_hasCompactSupport hg.compact : Integrable _ m).norm.integrableOn
  rw [← integral_mul_const]
  apply (norm_integral_le_integral_norm (fun x => g x * f x)).trans
  apply integral_mono (hi f).norm (hnorm.mul_const ‖f‖)
  intro x
  dsimp only
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (norm_nonneg _)

omit [FiniteDimensional ℝ E] in
theorem project_apply (f : E →ᵇ ℂ) :
    project m g hg f = ∫ x in O, g x * f x ∂m := rfl

theorem project_pair {μ : Measure ℝ} {T : ℝ} (d : Gaussian.Data (E →ᵇ ℂ) μ T)
    (ψ : ℝ → ℂ)
    (hi : Integrable (fun p : E × ℝ => g p.1 * (Gaussian.test ψ p.2 * d.K p.2 p.1))
      ((m.restrict O).prod volume)) :
    Integrable (fun η => Gaussian.test ψ η • (projectData d (project m g hg)).K η) ∧
    (∫ η, Gaussian.test ψ η • (projectData d (project m g hg)).K η) =
      ∫ x in O, (∫ η, Gaussian.test (fun t => g x * ψ t) η * d.K η x) ∂m := by
  have he : (fun η => Gaussian.test ψ η • (projectData d (project m g hg)).K η) =
      fun η => ∫ x in O, g x * (Gaussian.test ψ η * d.K η x) ∂m := by
    funext η
    rw [projectData_K, project_apply, smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_left_comm _ _ _)
  rw [he]
  refine ⟨hi.integral_prod_right, (integral_prod_symm _ hi).symm.trans ?_⟩
  rw [integral_prod _ hi]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => integral_congr_ae ?_
  refine Filter.Eventually.of_forall fun η => ?_
  have ht : Gaussian.test (fun t => g x * ψ t) η = g x * Gaussian.test ψ η := by
    rw [Gaussian.test, Gaussian.test, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_left_comm _ _ _)
  dsimp only
  rw [ht, mul_assoc]

end
end OnePatch.Physical.Geometry
