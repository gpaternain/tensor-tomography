import RMode
import ROperators
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]


theorem op_mul (P Q : Op (Test E)) (v : Test E) :
    applyOp (P * Q) v = applyOp P (applyOp Q v) := rfl

theorem op_add (P Q : Op (Test E)) (v : Test E) :
    applyOp (P + Q) v = applyOp P v + applyOp Q v := rfl

def factor (e : E) : Phase E →L[ℝ] ℝ :=
  (innerSL ℝ e).comp xiProj

def ed (e : E) : Phase E := (0,0,e)

def shearLetter (e : E) : Op (Test E) :=
  mult (factor e).hasTemperateGrowth * diffOp (ed e)

theorem rep_shear (e : E) (u : Test E) (z : Phase E) :
    rep (applyOp (shearLetter e) u) z = ⟪e,z.2.1⟫ • fderiv ℝ (rep u) z (ed e) := by
  rw [shearLetter,op_mul,rep_mult,rep_diffOp]
  rfl

theorem star_shear (e : E) : star (shearLetter e) = -shearLetter e := by
  rw [shearLetter,star_mul,star_mult,star_diffOp,neg_mul]
  congr 1
  apply op_ext
  intro v
  apply test_ext
  intro z
  rw [op_mul,op_mul,
    rep_diffOp,rep_mult,rep_diffOp]
  have hq : ⇑(rep (applyOp (mult (factor e).hasTemperateGrowth) v)) =
      (fun z => factor e z • rep v z) := funext (rep_mult _ _)
  rw [hq, fderiv_smul ((factor e).differentiableAt) ((rep v).differentiableAt)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.fderiv]
  have hz : factor e (ed e) = 0 := inner_zero_right e
  simp [hz]

def driftDir (z : Phase E) : Phase E := (1,0,-z.2.1)

def generator (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] : Op (Test E) :=
  diffOp (1,0,0) - ∑ i, shearLetter (stdOrthonormalBasis ℝ E i)

theorem generator_star : star (generator E) = - generator E := by
  simp only [generator,star_sub,star_diffOp,star_sum,star_shear,Finset.sum_neg_distrib]
  abel

theorem rep_generator (v : Test E) (z : Phase E) :
    rep (applyOp (generator E) v) z = fderiv ℝ (rep v) z (driftDir z) := by
  let b := stdOrthonormalBasis ℝ E
  let K : E →L[ℝ] Phase E := (0 : E →L[ℝ] ℝ).prod
    ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))
  let A : Op (Test E) →+ ℂ :=
    { toFun := fun P => rep (applyOp P v) z
      map_zero' := by simp
      map_add' := by intro P Q; rw [op_add,map_add]; rfl }
  have hs : driftDir z = ((1,0,0) : Phase E) - K z.2.1 := by
    simp [driftDir,K,Prod.mk_sub_mk]
  change A (diffOp (1,0,0) - ∑ i, shearLetter (b i)) = _
  rw [map_sub,map_sum,hs,map_sub]
  refine congrArg₂ (· - ·) (rep_diffOp _ _ _) ?_
  conv_rhs => rw [← b.sum_repr' z.2.1,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul]
  exact rep_shear (b i) v z

end
end OnePatch.Angular.Calculus.Realization
