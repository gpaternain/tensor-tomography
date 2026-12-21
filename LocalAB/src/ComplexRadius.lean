import Laurent

namespace OnePatch.Physical.Geometry.Contour
open OnePatch.Laurent OnePatch.Laurent.Circle MeasureTheory Real
open scoped BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 2000000

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {r T : ℝ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Complex frequencies, including the translated line tests. -/
def complexIntegral (r : ℝ) (U : ℝ →ᵇ W) (η : ℂ) : W :=
  (2*π : ℝ)⁻¹ • (∫ θ in (0 : ℝ)..(2*π), point r θ •
    (Complex.exp (-Complex.I * point r θ * η) • U θ))

theorem on_real_axis (r : ℝ) (U : ℝ →ᵇ W) (η : ℝ) :
    complexIntegral r U η = integral r U η := rfl

theorem complex_bound (hr : 0 < r) (U : ℝ →ᵇ W) (η : ℂ) :
    ‖complexIntegral r U η‖ ≤ r * (Real.exp (r*‖η‖) * ‖U‖) := by
  have hp : 0 < 2*π := mul_pos (by norm_num) pi_pos
  let A := r * (Real.exp (r*‖η‖) * ‖U‖)
  have hb (θ : ℝ) : ‖point r θ • (Complex.exp (-Complex.I * point r θ * η) • U θ)‖ ≤ A := by
    have hh : (-Complex.I * point r θ * η).re ≤ r * ‖η‖ := by
      apply (Complex.re_le_norm _).trans
      rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,point_norm hr,one_mul]
    rw [norm_smul,norm_smul,point_norm hr,Complex.norm_exp]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.mpr hh)
      (U.norm_coe_le_norm θ) (norm_nonneg _) (Real.exp_pos _).le) hr.le
  rw [complexIntegral,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 2*π) (fun θ _ => hb θ)
  rw [sub_zero,abs_of_pos hp,mul_comm A] at hi
  exact (mul_le_mul_of_nonneg_left hi (inv_pos.mpr hp).le).trans_eq
    (inv_mul_cancel_left₀ hp.ne' A)

variable [CompleteSpace W]

private theorem complex_eq (hr : 0 < r) (U : ℝ →ᵇ W) (η : ℂ) :
    (circle hr).R (NormedSpace.exp ℂ ((η * -Complex.I) • (circle hr).T) U) = complexIntegral r U η := by
  change ((2*π : ℝ) : ℂ)⁻¹ • (∫ θ in (0 : ℝ)..(2*π),
    multiply hr (NormedSpace.exp ℂ (((η : ℂ) * -Complex.I) • multiply hr) U) θ) = _
  rw [← Complex.ofReal_inv,Complex.coe_smul]
  unfold complexIntegral
  simp_rw [multiply_apply,exp_apply]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [show (η : ℂ) * -Complex.I * point r θ = -Complex.I * point r θ * η by ring]

theorem complex_series (hr : 0 < r) (m : ℕ)
    (p : FormalMultilinearSeries ℝ (ℝ × V) W) (b : V)
    (h : r⁻¹ • ((1,b) : ℝ × V) ∈ EMetric.ball 0 p.radius) (η : ℂ) :
    HasSum (fun j : ℕ => ((η * -Complex.I)^j / (j.factorial : ℂ)) •
      term p (j+m) (1,b)) (complexIntegral r (boundary hr m p b) η) := by
  let C := circle (W := W) hr
  let U := boundary hr m p b
  have hexp := expansion hr m p b h
  rw [← complex_eq hr]
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (((η : ℂ) * -Complex.I) • C.T)
  have hh := C.R.hasSum (((ContinuousLinearMap.apply ℂ (ℝ →ᵇ W)) U).hasSum hs)
  apply hh.congr_fun
  intro j
  change _ = C.R (((j.factorial : ℂ)⁻¹ • (((η : ℂ) * -Complex.I) • C.T)^j) U)
  rw [smul_pow,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    map_smul,map_smul,C.extract hexp,smul_smul]
  congr 1
  ring

/-- Deformation uses the same Laurent coefficients on both circles. -/
theorem change_radius (hr : 0 < r) (ht : 0 < T) (m : ℕ)
    (p : FormalMultilinearSeries ℝ (ℝ × V) W) (b : V)
    (h : r⁻¹ • ((1,b) : ℝ × V) ∈ EMetric.ball 0 p.radius)
    (h' : T⁻¹ • ((1,b) : ℝ × V) ∈ EMetric.ball 0 p.radius) (η : ℂ) :
    complexIntegral T (boundary ht m p b) η = complexIntegral r (boundary hr m p b) η :=
  (complex_series ht m p b h' η).unique (complex_series hr m p b h η)

/-- A strict exponential margin on translated complex frequencies.
The bound uses the uniform norm on the smaller circle. -/
theorem translated_bound (hr : 0 < r) (ht : 0 < T) (m : ℕ)
    (p : FormalMultilinearSeries ℝ (ℝ × V) W) (b : V)
    (h : r⁻¹ • ((1,b) : ℝ × V) ∈ EMetric.ball 0 p.radius)
    (h' : T⁻¹ • ((1,b) : ℝ × V) ∈ EMetric.ball 0 p.radius)
    (half : r = T/2) {z : ℂ} (hz : ‖z‖ ≤ 3/2) {ε : ℝ} (he : 0 < ε) :
    ‖complexIntegral T (boundary ht m p b) (z / ε)‖ ≤
      (r * ‖boundary hr m p b‖) * Real.exp ((3*T/4)/ε) := by
  rw [change_radius hr ht m p b h h']
  apply (complex_bound hr _ _).trans
  rw [mul_comm (Real.exp _), ← mul_assoc, norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos he, ← mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (by nlinarith only [half,mul_le_mul_of_nonneg_left hz hr.le]) he.le)

end
end OnePatch.Physical.Geometry.Contour
