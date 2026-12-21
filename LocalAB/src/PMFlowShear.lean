import RCoordinate
import RCharacteristic
import MPHLinear

/-! The shear factor splits as the slope coordinate followed by the
spatial frequency operator. Their imaginary factors cancel. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6400

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*}

theorem shear_factor (w : Setting Ψ) (i : Index E) (v : Test E) :
    applyOp (shearLetter (stdOrthonormalBasis ℝ E i)) v =
      action w (coordinate (stdOrthonormalBasis ℝ E i)) (action w (dirs xiProj i) v) := by
  let e := stdOrthonormalBasis ℝ E i
  let L := factor e
  let u := action w (freqDir L) v
  apply test_ext
  intro z
  have he : ⇑(rep u) = fun k => L k • rep (rotate v) k := funext fun k => by
    unfold u
    rw [freqDir_apply,rep_rotate]
  have hi : ⇑(rep (rotate v)) = fun k => Complex.I * rep v k := funext (rep_rotate v)
  have hz : L (ed e) = 0 := inner_zero_right e
  change rep (applyOp (shearLetter e) v) z = rep (-rotate (applyOp (diffOp (ed e)) u)) z
  rw [rep_shear,map_neg]
  change _ = -(rep (rotate (applyOp (diffOp (ed e)) u)) z)
  rw [rep_rotate,rep_diffOp,he,
    fderiv_smul L.differentiableAt (rep (rotate v)).differentiableAt,hi,
    fderiv_const_mul (rep v).differentiableAt]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.fderiv,hz,zero_smul,add_zero,
    zero_add,smul_eq_mul]
  rw [mul_smul_comm,← mul_assoc,Complex.I_mul_I,neg_one_mul,smul_neg,neg_neg]
  rfl

theorem physical_generator (v : Test E) (y : ℝ × E) (q : E) :
    physical (applyOp (generator E) v) y q =
      physical (applyOp (diffOp (1,0,0)) v) y q -
        ∑ i, physical (applyOp (shearLetter (stdOrthonormalBasis ℝ E i)) v) y q := by
  let A : Op (Test E) →+ ℂ :=
    { toFun := fun P => physical (applyOp P v) y q
      map_zero' := by
        change physical 0 y q = 0
        rw [show physical (0 : Test E) = 0 from map_zero (physicalLinear E)]
        rfl
      map_add' := by intro P Q; rw [op_add,physical_add]; rfl }
  change A (diffOp (1,0,0) - ∑ i, shearLetter (stdOrthonormalBasis ℝ E i)) = _
  rw [map_sub,map_sum]
  rfl

end
end OnePatch.Angular.Calculus.Realization
