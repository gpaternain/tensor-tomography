import AngleAverage
import SlopeExtension
/-! The sign vector of an angular frequency converts a polystrip estimate
into a one-dimensional estimate with frequency equal to its taxicab length. -/

namespace OnePatch.Physical.Geometry.Contour
open Filter Set
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

open Real MeasureTheory
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {m p : ℕ} {ρ : ℝ}

def orbitLine (k : Frequencies p) (x : Fin p → ℝ) (z : ℂ) : Fin p → ℂ :=
  fun i => x i + ((k i).sign : ℂ) * z

def orbitLength (k : Frequencies p) : ℤ := ∑ i, |k i|

theorem orbitLength_cast (k : Frequencies p) : (orbitLength k : ℝ) = taxicab k := by
  simp [orbitLength,taxicab,Int.cast_abs]

theorem orbitLine_strip (k : Frequencies p) (x : Fin p → ℝ) {z : ℂ} (hz : |z.im| ≤ ρ) :
    ∀ i, |(orbitLine k x z i).im| ≤ ρ := by
  intro i
  simp only [orbitLine,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.intCast_im,
    Complex.intCast_re,zero_mul,add_zero,zero_add,abs_mul]
  by_cases h : k i = 0
  · simpa [h] using (abs_nonneg _).trans hz
  rw [← Int.cast_abs,Int.abs_sign_of_nonzero h,Int.cast_one,one_mul]
  exact hz

theorem angularPhase_line (k : Frequencies p) (x : Fin p → ℝ) (z : ℂ) :
    angularPhase k (orbitLine k x z) =
      angularPhase k (realAngles x) + (orbitLength k : ℂ) * Complex.I * z := by
  rw [angularPhase_apply,angularPhase_apply,orbitLength,Int.cast_sum,Finset.sum_mul,
    Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (k i : ℂ) * ((k i).sign : ℂ) = ((|k i|:ℤ):ℂ) := by
    rw [← Int.cast_mul,mul_comm,Int.sign_mul_self,Int.natCast_natAbs]
  simp only [orbitLine,realAngles,← h]
  ring

theorem orbitLine_periodic (k : Frequencies p) (x : Fin p → ℝ) (z : ℂ) :
    orbitLine k x (z+2*π) = fun i => orbitLine k x z i + ((k i).sign : ℂ) * (2*π) := by
  ext i
  simp only [orbitLine,mul_add,add_assoc]

def angularIntegrand (g : (Fin p → ℂ) → W) (k : Frequencies p) (x : Fin p → ℝ) : W :=
  Complex.exp (-angularPhase k (realAngles x)) • g (realAngles x)

def realShift (k : Frequencies p) (t : ℝ) (x : Fin p → ℝ) : Fin p → ℝ :=
  fun i => x i + ((k i).sign : ℝ) * t

theorem angularIntegrand_shift (g : (Fin p → ℂ) → W) (k : Frequencies p)
    (x : Fin p → ℝ) (t : ℝ) :
    angularIntegrand g k (realShift k t x) =
      Complex.exp (-(orbitLength k : ℂ)*Complex.I*t) •
        (Complex.exp (-angularPhase k (realAngles x)) • g (orbitLine k x t)) := by
  have hs : realAngles (realShift k t x) = orbitLine k x t := by
    ext i
    simp [realAngles,realShift,orbitLine]
  rw [angularIntegrand,hs,angularPhase_line,neg_add,neg_mul,neg_mul,add_comm,
    Complex.exp_add,mul_smul]

end
end OnePatch.Physical.Geometry.Contour
