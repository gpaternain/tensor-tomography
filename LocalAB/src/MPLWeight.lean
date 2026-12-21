import MBReal
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.L2Space
namespace OnePatch.Midpoint
open MeasureTheory Filter Set OnePatch.Physical.Geometry.Contour
open scoped ComplexConjugate InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

variable {p : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Scalar Gaussian and its real-frequency majorant. -/
def gaussWeight (a : ℝ) (x : Fin p → ℝ) := Real.exp (-a * ∑ i, x i ^ 2)

def traceChar (η x : Fin p → ℝ) : ℂ := Complex.exp (bandPhase η (realAngles x))

theorem traceChar_norm (η x : Fin p → ℝ) : ‖traceChar η x‖ = 1 := band_real_unit _ _

theorem traceChar_cont : Continuous (fun z : (Fin p → ℝ) × (Fin p → ℝ) => traceChar z.1 z.2) := by
  simp only [traceChar, bandPhase_real]
  fun_prop

theorem gaussWeight_cont (a : ℝ) : Continuous (gaussWeight (p := p) a) := by
  unfold gaussWeight
  fun_prop

theorem gaussWeight_int {a : ℝ} (ha : 0 < a) : Integrable (gaussWeight (p := p) a) := by
  have ht := GaussianFourier.integrable_cexp_neg_mul_sum_add
    (b := (a:ℂ)) (by simpa using ha) (fun _ : Fin p => (0:ℂ))
  have he (x : Fin p → ℝ) : (gaussWeight a x : ℂ) =
      Complex.exp (-(a:ℂ) * ∑ i, (x i : ℂ)^2) := by
    simp [gaussWeight,Complex.ofReal_exp]
  have hn (x : Fin p → ℝ) : ‖Complex.exp (-(a:ℂ) * ∑ i, (x i : ℂ)^2)‖ = gaussWeight a x := by
    rw [← he,Complex.norm_real,Real.norm_eq_abs,gaussWeight,abs_of_pos (Real.exp_pos _)]
  simpa only [zero_mul,Finset.sum_const_zero,add_zero, hn] using ht.norm

def weightTransform (w : (Fin p → ℝ) → ℝ) (η : Fin p → ℝ) : ℂ :=
  ∫ x, (w x : ℂ) * traceChar η x

def gaussKernel (η : Fin p → ℝ) :=
  ‖(Real.pi:ℂ) ^ ((p:ℂ)/2)‖ * gaussWeight (1/4) η

theorem gaussKernel_eq (η : Fin p → ℝ) :
    ‖weightTransform (gaussWeight 1) η‖ = gaussKernel η := by
  have he (x : Fin p → ℝ) :
      (gaussWeight 1 x : ℂ) * traceChar η x =
      Complex.exp (-(1:ℂ) * (∑ i, (x i : ℂ)^2) + ∑ i, ((η i:ℂ) * (-Complex.I)) * x i) := by
    simp [traceChar,bandPhase_apply,realAngles,gaussWeight,Complex.ofReal_exp,Complex.exp_add]
  have hq (i : Fin p) : ((η i:ℂ) * (-Complex.I))^2 = -((η i:ℂ)^2) := by
    rw [mul_pow,neg_sq,Complex.I_sq,mul_neg_one]
  unfold weightTransform
  simp_rw [he]
  rw [GaussianFourier.integral_cexp_neg_mul_sum_add (b := 1) (by norm_num)
    (fun i => (η i:ℂ) * (-Complex.I))]
  simp only [hq, Finset.sum_neg_distrib,div_one,mul_one,Fintype.card_fin,norm_mul]
  unfold gaussKernel
  congr 1
  have he' : (gaussWeight (1/4) η : ℂ) = Complex.exp ((-(∑ i, (η i:ℂ)^2))/4) := by
    simp only [gaussWeight, Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,
      Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_sum,Complex.ofReal_pow]
    congr 1
    ring
  rw [← he',Complex.norm_real,Real.norm_eq_abs,gaussWeight,abs_of_pos (Real.exp_pos _)]

end
end OnePatch.Midpoint
