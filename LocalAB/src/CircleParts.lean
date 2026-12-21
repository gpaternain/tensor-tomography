import Laurent
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace OnePatch.Physical.Geometry.Contour
open Real OnePatch.Laurent.Circle
open scoped BoundedContinuousFunction
noncomputable section

variable {T : ℝ}

private theorem point_deriv (T θ : ℝ) :
    HasDerivAt (point T) (Complex.I * point T θ) θ := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := by
    simpa using (hasDerivAt_id' θ).ofReal_comp
  unfold point
  convert ((h.mul_const Complex.I).cexp.const_mul (T : ℂ)) using 1
  ring

/-- The contour transform of a vertical derivative. The endpoint values and
tangential derivative of the trace suffice. -/
theorem vertical_parts (hT : 0 < T) (U W : ℝ →ᵇ ℂ) (η : ℝ)
    (endpoints : U (2*π) = U 0)
    (ht : ∀ θ, HasDerivAt U (Complex.I * point T θ * W θ) θ) :
    integral T W η = Complex.I * (η : ℂ) * integral T U η := by
  let e := fun θ : ℝ => Complex.exp (-Complex.I * point T θ * η)
  let G := fun (Z : ℝ →ᵇ ℂ) (θ : ℝ) => point T θ * (e θ * Z θ)
  let F := fun θ : ℝ => e θ * U θ
  let D := fun θ : ℝ => Complex.I * (G W θ - Complex.I * (η : ℂ) * G U θ)
  have hd (θ : ℝ) : HasDerivAt F (D θ) θ := by
    have he := (((point_deriv T θ).const_mul (-Complex.I)).mul_const (η : ℂ)).cexp
    convert he.mul (ht θ) using 1
    dsimp [D,G,e]
    ring
  have cont (Z : ℝ →ᵇ ℂ) : Continuous (G Z) := by
    have hp : Continuous (point T) := by
      simpa only [power,BoundedContinuousFunction.coe_ofNormedAddCommGroup,zpow_one] using
        (power hT 1).continuous
    unfold G e
    fun_prop
  have hu : Continuous (fun θ => Complex.I * (η : ℂ) * G U θ) :=
    continuous_const.mul (cont U)
  have hD : Continuous D := continuous_const.mul ((cont W).sub hu)
  have hperiod : point T (2*π) = point T 0 := by
    simp [point, Complex.exp_two_pi_mul_I]
  have heq : F (2*π) = F 0 := by
    unfold F e
    rw [endpoints,hperiod]
  have hzero := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => hd θ) (hD.intervalIntegrable 0 (2*π))
  rw [heq,sub_self] at hzero
  unfold D at hzero
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((cont W).intervalIntegrable _ _)
    (hu.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hzero
  have hid := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero)
  unfold integral
  simp only [Complex.real_smul,smul_eq_mul]
  change _ * (∫ θ in (0 : ℝ)..(2*π), G W θ) =
    _ * (_ * (∫ θ in (0 : ℝ)..(2*π), G U θ))
  rw [hid]
  ring

end
end OnePatch.Physical.Geometry.Contour

