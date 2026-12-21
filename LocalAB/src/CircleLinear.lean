import Laurent

/-! Contour integration at fixed frequency is a bounded complex linear
functional. Its base derivative, and that of a contour moment, can
therefore be computed on the boundary function before integration. -/

namespace OnePatch.Physical.Geometry.Contour
open OnePatch.Laurent.Circle
open scoped BoundedContinuousFunction
noncomputable section

variable {T : ℝ}

def transform (hT : 0 < T) (η : ℝ) : (ℝ →ᵇ ℂ) →L[ℂ] ℂ :=
  (circle hT).R.comp (NormedSpace.exp ℂ (((η : ℂ) * -Complex.I) • multiply hT))

theorem transform_apply (hT : 0 < T) (η : ℝ) (U : ℝ →ᵇ ℂ) :
    transform hT η U = integral T U η :=
  transform_eq_integral hT U η

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → ℝ →ᵇ ℂ} {x : E}

theorem differentiable_transform (hT : 0 < T) (η : ℝ) (hU : DifferentiableAt ℝ U x) :
    DifferentiableAt ℝ (fun y => integral T (U y) η) x := by
  simp_rw [← transform_apply hT]
  exact ((transform hT η).restrictScalars ℝ).differentiableAt.comp x hU

theorem dx_transform (hT : 0 < T) (η : ℝ) (hU : DifferentiableAt ℝ U x) (v : E) :
    fderiv ℝ (fun y => integral T (U y) η) x v =
      integral T (fderiv ℝ U x v) η := by
  simp_rw [← transform_apply hT]
  exact DFunLike.congr_fun
    ((((transform hT η).restrictScalars ℝ).hasFDerivAt).comp x hU.hasFDerivAt).fderiv v

theorem differentiable_multiply (hT : 0 < T) (j : ℕ) (hU : DifferentiableAt ℝ U x) :
    DifferentiableAt ℝ (fun y => (multiply hT)^[j] (U y)) x := by
  simp_rw [← ContinuousLinearMap.coe_pow]
  exact (((multiply (W := ℂ) hT)^j).restrictScalars ℝ).differentiableAt.comp x hU

theorem dx_multiply (hT : 0 < T) (j : ℕ) (hU : DifferentiableAt ℝ U x) (v : E) :
    fderiv ℝ (fun y => (multiply hT)^[j] (U y)) x v =
      (multiply hT)^[j] (fderiv ℝ U x v) := by
  simp_rw [← ContinuousLinearMap.coe_pow]
  exact DFunLike.congr_fun
    (((((multiply (W := ℂ) hT)^j).restrictScalars ℝ).hasFDerivAt).comp x hU.hasFDerivAt).fderiv v

end
end OnePatch.Physical.Geometry.Contour
