import REnergy
import RatioScalarLog
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*} (w : Setting Ψ)

def spectral (z : Phase E) := W w.N (gap w) (bb w z)
def reciprocal (z : Phase E) := ((bb w z)⁻¹)^8 * (tt w z * (bb w z)⁻¹)^w.N

omit [FiniteDimensional ℝ E] [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem spectral_temp : HasTemperateGrowth (spectral w (E := E)) := by
  unfold spectral W
  simp_rw [div_eq_mul_inv]
  exact temp_mul (temp_pow (bb_temp w) 8) (temp_pow (temp_mul (bb_temp w)
    (temp_inv (tt_temp w) (tt_ge w))) w.N)

omit [FiniteDimensional ℝ E] [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem reciprocal_temp : HasTemperateGrowth (reciprocal w (E := E)) :=
  temp_mul (temp_pow (temp_inv (bb_temp w) (bb_ge w)) 8)
    (temp_pow (temp_mul (tt_temp w) (temp_inv (bb_temp w) (bb_ge w))) w.N)

variable (E Ψ) in
def filterOp : Family E Ψ := fun w => mult (spectral_temp w)
variable (E Ψ) in
def recoverOp : Family E Ψ := fun w => mult (reciprocal_temp w)

theorem filter_acts : Acts (filterOp E Ψ) spectral := fun _ => rep_mult _
theorem recover_acts : Acts (recoverOp E Ψ) reciprocal := fun _ => rep_mult _

omit [FiniteDimensional ℝ E] [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] [InnerProductSpace ℝ E] in
theorem reciprocal_eq (z : Phase E) : spectral w z * reciprocal w z = 1 := by
  have hb := (zero_lt_one.trans_le (bb_ge w z)).ne'
  have ht := (zero_lt_one.trans_le (tt_ge w z)).ne'
  change ((bb w z)^8 * (bb w z / tt w z)^w.N) * _ = _
  rw [reciprocal,mul_mul_mul_comm,← mul_pow,← mul_pow,mul_inv_cancel₀ hb,
    ← mul_assoc,div_mul_cancel₀ _ ht,mul_inv_cancel₀ hb,one_pow,one_pow,one_mul]

theorem filter_unit : Denominator.isInverse (filterOp E Ψ) (recoverOp E Ψ) :=
  ⟨(filter_acts.mul recover_acts).ext (Acts.one.congr
      (fun w z => (reciprocal_eq w z).symm)),
    (recover_acts.mul filter_acts).ext (Acts.one.congr
      (fun w z => by rw [mul_comm,reciprocal_eq]))⟩

end
end OnePatch.Angular.Calculus.Realization
