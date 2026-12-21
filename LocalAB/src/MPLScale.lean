import MPLWeight

/-! Dilation of the Gaussian cutoff preserves the mass of its frequency kernel. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Set OnePatch.Physical.Geometry.Contour
open scoped ComplexConjugate InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

variable {p : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def ballWeight (t : ℝ) (x : Fin p → ℝ) := gaussWeight 1 (t⁻¹ • x)

def ballKernel (t : ℝ) (x : Fin p → ℝ) :=
  t ^ Module.finrank ℝ (Fin p → ℝ) * gaussKernel (t • x)

theorem ballWeight_lower {t : ℝ} (ht : 0 < t) {x : Fin p → ℝ} (hx : ‖x‖ ≤ t) :
    1 ≤ Real.exp p * ballWeight t x := by
  unfold ballWeight gaussWeight
  rw [← Real.exp_add,Real.one_le_exp_iff]
  have hle : ‖t⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ ht,mul_one]
    exact hx
  have hs : (∑ i, (t⁻¹ • x) i ^ 2) ≤ ∑ _ : Fin p, (1:ℝ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h := (norm_le_pi_norm (t⁻¹ • x) i).trans hle
    rw [Real.norm_eq_abs] at h
    exact (sq_le_one_iff_abs_le_one _).mpr h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
  linarith

theorem ballWeight_transform {t : ℝ} (ht : 0 < t) (η : Fin p → ℝ) :
    ‖weightTransform (ballWeight t) η‖ = ballKernel t η := by
  have he (x : Fin p → ℝ) : traceChar (t • η) (t⁻¹ • x) = traceChar η x := by
    simp only [traceChar,bandPhase_real,Pi.smul_apply,smul_eq_mul]
    congr 3
    apply Finset.sum_congr rfl
    intro i _
    field_simp
    ring
  have hw : weightTransform (ballWeight t) η =
      t ^ Module.finrank ℝ (Fin p → ℝ) • weightTransform (gaussWeight 1) (t • η) := by
    unfold weightTransform
    rw [← Measure.integral_comp_inv_smul_of_nonneg volume _ ht.le]
    simp only [he,ballWeight]
  rw [hw,norm_smul,Real.norm_of_nonneg (by positivity),gaussKernel_eq]
  rfl

theorem gaussKernel_int : Integrable (gaussKernel (p := p)) :=
  (gaussWeight_int (p := p) (by norm_num : 0 < (1:ℝ)/4)).const_mul _

theorem gaussKernel_nn (x : Fin p → ℝ) : 0 ≤ gaussKernel x := by
  unfold gaussKernel gaussWeight
  positivity

theorem ballKernel_cont (t : ℝ) : Continuous (ballKernel (p := p) t) := by
  unfold ballKernel gaussKernel gaussWeight
  fun_prop

theorem ballKernel_even (t : ℝ) (x : Fin p → ℝ) : ballKernel t (-x) = ballKernel t x := by
  simp [ballKernel,gaussKernel,gaussWeight]

theorem ballKernel_mass {t : ℝ} (ht : 0 < t) :
    (∫ x : Fin p → ℝ, ballKernel t x) = ∫ x : Fin p → ℝ, gaussKernel x := by
  unfold ballKernel
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume _ t (hR := ht.le),
    smul_eq_mul, mul_inv_cancel_left₀ (by positivity)]

end
end OnePatch.Midpoint
