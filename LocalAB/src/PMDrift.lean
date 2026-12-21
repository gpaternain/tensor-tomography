import PMFlowShift
import PMCommuteDeriv
import MDOperators

/-! Pointwise action of a first order perturbation in the slope variables.
The vector coefficient carries its physical sign, including any minus
sign from the Fourier convention. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6400

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*} {w : Setting Ψ} {P Q χ : Family E Ψ}
    {g : ℝ × E → E → E} {a b c : ℝ × E → E → ℝ}

def DriftAction (w : Setting Ψ) (P : Family E Ψ) (g : ℝ × E → E → E)
    (b : ℝ × E → E → ℝ) : Prop :=
  ∀ v : Test E, ∀ y q, physical (action w P v) y q =
    fderiv ℝ (physical v y) q (g y q) + (b y q : ℂ) * physical v y q

theorem physical_slope_diff (v : Test E) (y : ℝ × E) :
    Differentiable ℝ (physical v y) := by
  obtain ⟨H,_,hH⟩ := physical_joint_schwartz v
  have he : physical v y = fun q => H (y.1,y.2,q) := funext (hH y.1 y.2)
  rw [he]
  exact H.differentiable.comp ((differentiable_const y.1).prodMk
    ((differentiable_const y.2).prodMk differentiable_id))

theorem physical_spacetime_diff (v : Test E) (q : E) :
    Differentiable ℝ (fun y : ℝ × E => physical v y q) := by
  obtain ⟨H,_,hH⟩ := physical_joint_schwartz v
  simp only [hH]
  exact H.differentiable.comp (differentiable_fst.prodMk
    (differentiable_snd.prodMk (differentiable_const q)))

namespace DriftAction

theorem unit : DriftAction w (1 : Family E Ψ) (fun _ _ => 0) (fun _ _ => 1) := by
  intro v y q
  rw [map_zero,Complex.ofReal_one,one_mul,zero_add]
  rfl

theorem slope (i : Index E) :
    DriftAction w (dirs etaProj i) (fun _ _ => -stdOrthonormalBasis ℝ E i) (fun _ _ => 0) := by
  intro v y q
  let e := stdOrthonormalBasis ℝ E i
  have hl : HasDerivAt (fun h : ℝ => q + h • e) e 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const e).const_add q)
  have hd := (physical_slope_diff v y q).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  unfold e at hd
  rw [map_neg,hd.unique (physical_direction w i v y q),neg_neg,Complex.ofReal_zero,
    zero_mul,add_zero]

theorem scalar (h : DriftAction w P g b) (ha : ScalarAction w Q a) :
    DriftAction w (Q * P) (fun y q => a y q • g y q) (fun y q => a y q * b y q) := by
  intro v y q
  change physical (action w Q (action w P v)) y q = _
  rw [ha,h,map_smul,Complex.real_smul,Complex.ofReal_mul,mul_add,mul_assoc]

theorem sum {ι : Type*} (s : Finset ι) {R : ι → Family E Ψ}
    {G : ι → ℝ × E → E → E} {B : ι → ℝ × E → E → ℝ}
    (h : ∀ i ∈ s, DriftAction w (R i) (G i) (B i)) :
    DriftAction w (∑ i ∈ s, R i) (fun y q => ∑ i ∈ s, G i y q)
      (fun y q => ∑ i ∈ s, B i y q) := by
  intro v y q
  let A : Family E Ψ →+ Test E := {
    toFun := fun R => action w R v
    map_zero' := by rw [map_zero]; rfl
    map_add' := fun R T => by rw [map_add]; rfl }
  change physical (A (∑ i ∈ s, R i)) y q = _
  rw [map_sum,physical_finset_sum,map_sum,Complex.ofReal_sum,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i hi => h i hi v y q)

end DriftAction
end
end OnePatch.Angular.Calculus.Realization
