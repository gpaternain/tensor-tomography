import RSlab
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

open SchwartzMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]


def liftTest (A : 𝓢(Phase E, ℂ) →ₗ[ℝ] 𝓢(Phase E, ℂ))
    (h : ∀ u, Inside u → Inside (A u)) : Module.End ℝ (Test E) :=
  (identify E).toLinearMap.comp ((A.comp rep).codRestrict (slab E) (fun v => h _ (inside v)))

theorem rep_liftTest (A : 𝓢(Phase E, ℂ) →ₗ[ℝ] 𝓢(Phase E, ℂ))
    (h : ∀ u, Inside u → Inside (A u)) (v : Test E) :
    rep (liftTest A h v) = A (rep v) := rep_identify _

def times {a : Phase E → ℝ} (ha : HasTemperateGrowth a) : Module.End ℝ (Test E) :=
  liftTest (bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ).flip ha).toLinearMap (by
    intro v hv z hz
    filter_upwards [hv z hz] with x hx
    change a x • v x = 0
    rw [hx,smul_zero])

theorem rep_times {a : Phase E → ℝ} (ha : HasTemperateGrowth a) (v : Test E) (z : Phase E) :
    rep (times ha v) z = a z • rep v z := by
  rw [times,rep_liftTest]
  rfl

def mult {a : Phase E → ℝ} (ha : HasTemperateGrowth a) : Op (Test E) :=
  bundle (times ha) (times ha) (by
    intro v u
    rw [inner_rep,inner_rep]
    simp_rw [rep_times,real_inner_smul_left,real_inner_smul_right])

theorem rep_mult {a : Phase E → ℝ} (ha : HasTemperateGrowth a) (v : Test E) (z : Phase E) :
    rep (applyOp (mult ha) v) z = a z • rep v z := rep_times ha v z

theorem star_mult {a : Phase E → ℝ} (ha : HasTemperateGrowth a) :
    star (mult ha) = mult ha := rfl

def partialOp (d : Phase E) : Module.End ℝ (Test E) :=
  liftTest (pderivCLM ℝ d).toLinearMap (by
    intro v hv z hz
    have he : ⇑v =ᶠ[𝓝 z] (fun _ => (0:ℂ)) := hv z hz
    filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
    change fderiv ℝ v y d = 0
    rw [hy,fderiv_const_apply]
    rfl)

theorem rep_partial (d : Phase E) (v : Test E) (z : Phase E) :
    rep (partialOp d v) z = fderiv ℝ (rep v) z d := by
  rw [partialOp,rep_liftTest]
  rfl

theorem by_parts (d : Phase E) (v u : Test E) :
    ⟪partialOp d v,u⟫ = ⟪v,-partialOp d u⟫ := by
  rw [inner_neg_right,inner_rep,inner_rep]
  have h := integrable_rep (partialOp d v) u
  have g := integrable_rep v (partialOp d u)
  simp_rw [rep_partial] at h g ⊢
  have hparts := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (f := ⇑(rep v)) (g := ⇑(rep u)) (v := d) (B := innerSL ℝ)
    h g (integrable_rep v u) (rep v).differentiable (rep u).differentiable
  exact (neg_neg _).symm.trans (congrArg Neg.neg hparts.symm)

def diffOp (d : Phase E) : Op (Test E) :=
  bundle (partialOp d) (-partialOp d) (by_parts d)

theorem star_diffOp (d : Phase E) : star (diffOp d) = -diffOp d := by
  apply op_ext
  intro v
  rfl

theorem rep_diffOp (d : Phase E) (v : Test E) (z : Phase E) :
    rep (applyOp (diffOp d) v) z = fderiv ℝ (rep v) z d := rep_partial d v z

end
end OnePatch.Angular.Calculus.Realization
