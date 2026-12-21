import Laurent
import Fourier
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! One and the same circle transform serves as a Laurent coefficient
extractor and as Gaussian contour data. The amplitude includes the
Jacobian and the normalizing factor. -/
namespace OnePatch.Physical.Geometry
open Real MeasureTheory Set Laurent.Circle
open scoped BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

abbrev circleMeasure : Measure ℝ := volume.restrict (Ioc 0 (2*π))

theorem circle_sfinite : SFinite circleMeasure := by infer_instance

variable {W E X : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℝ} {μ : Measure ℝ}

def circleData (hr : 0 < r) (U : ℝ →ᵇ W) : Gaussian.Data W circleMeasure r where
  z := point r
  a θ := (2*π:ℝ)⁻¹ • (point r θ • U θ)
  point := by unfold point; fun_prop
  amplitude := by unfold point; fun_prop
  bound θ := (point_norm hr θ).le
  integrable := by
    have h : Continuous (fun θ => (2*π:ℝ)⁻¹ • (point r θ • U θ)) := by
      unfold point
      fun_prop
    exact (h.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem circleData_K (hr : 0 < r) (U : ℝ →ᵇ W) (η : ℝ) :
    (circleData hr U).K η = Laurent.Circle.integral r U η := by
  rw [Gaussian.Data.K,Laurent.Circle.integral,
    intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π),← integral_smul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun θ => ?_
  dsimp only [circleData]
  rw [smul_comm (Complex.exp _) ((2*π:ℝ)⁻¹),smul_comm (Complex.exp _) (point _ _)]

def projectData (d : Gaussian.Data W μ r) (P : W →L[ℂ] E) : Gaussian.Data E μ r where
  z := d.z
  a := P ∘ d.a
  point := d.point
  amplitude := P.continuous.comp d.amplitude
  bound := d.bound
  integrable := P.integrable_comp d.integrable

theorem data_integrable (d : Gaussian.Data W μ r) (η : ℝ) :
    Integrable (fun θ => Complex.exp (-Complex.I * d.z θ * η) • d.a θ) μ := by
  have ha := d.amplitude
  have hz := d.point
  apply (d.integrable.norm.const_mul (Real.exp (r*|η|))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop))
  refine Filter.Eventually.of_forall fun θ => ?_
  rw [norm_smul,Complex.norm_exp]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (d.bound θ) (abs_nonneg η)

theorem projectData_K [CompleteSpace W] [CompleteSpace E]
    (d : Gaussian.Data W μ r) (P : W →L[ℂ] E) (η : ℝ) :
    (projectData d P).K η = P (d.K η) := by
  rw [Gaussian.Data.K,Gaussian.Data.K,← P.integral_comp_comm (data_integrable d η)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun _ => (map_smul P _ _).symm)

variable [TopologicalSpace X]

def circleEval (hr : 0 < r) (U : ℝ →ᵇ (X →ᵇ W)) (x : X) :
    Gaussian.Data W circleMeasure r :=
  projectData (circleData hr U) (BoundedContinuousFunction.evalCLM ℂ x)

theorem circleEval_K [CompleteSpace W] (hr : 0 < r) (U : ℝ →ᵇ (X →ᵇ W)) (x : X) (η : ℝ) :
    (circleEval hr U x).K η = Laurent.Circle.integral r U η x := by
  rw [circleEval,projectData_K,circleData_K]
  rfl

end
end OnePatch.Physical.Geometry
