import RAction
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

open SchwartzMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*}

def rotate : Module.End ℝ (Test E) :=
  liftTest (bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℂ).flip
    (HasTemperateGrowth.const Complex.I)).toLinearMap (by
      intro v hv z hz
      filter_upwards [hv z hz] with x hx
      change Complex.I • v x = 0
      rw [hx,smul_zero])

theorem rep_rotate (v : Test E) (z : Phase E) :
    rep (rotate v) z = Complex.I * rep v z := by
  rw [rotate,rep_liftTest]
  rfl

theorem rotate_skew (v u : Test E) : ⟪rotate v,u⟫ = ⟪v,-rotate u⟫ := by
  rw [inner_neg_right,inner_rep,inner_rep,← integral_neg]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [rep_rotate,rep_rotate,real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ]
  simp [RCLike.inner_apply',Complex.mul_re,Complex.mul_im]
  ring

def imaginary : Family E Ψ := fun _ => bundle rotate (-rotate) rotate_skew

def freqDir (L : Phase E →L[ℝ] ℝ) : Family E Ψ :=
  (fun _ => mult L.hasTemperateGrowth) * imaginary

theorem freqDir_apply (L : Phase E →L[ℝ] ℝ) (w : Setting Ψ) (v : Test E) (z : Phase E) :
    rep (action w (freqDir L) v) z = L z • (Complex.I * rep v z) := by
  change rep (applyOp (mult L.hasTemperateGrowth) (rotate v)) z = _
  rw [rep_mult,rep_rotate]

theorem freqDir_mul (L K : Phase E →L[ℝ] ℝ) :
    Acts (freqDir L * freqDir K : Family E Ψ) (fun _ z => -(L z * K z)) := by
  intro w v z
  change rep (action w (freqDir L) (action w (freqDir K) v)) z = _
  rw [freqDir_apply,freqDir_apply,mul_smul_comm,← mul_assoc,Complex.I_mul_I,
    neg_one_mul,smul_smul,neg_smul,smul_neg]

theorem freqDir_skew (L : Phase E →L[ℝ] ℝ) :
    star (freqDir L : Family E Ψ) = -freqDir L := by
  apply action_ext
  intro w v
  apply ext_inner_right ℝ
  intro u
  rw [action_adj,map_neg]
  change _ = ⟪-action w (freqDir L) v,u⟫
  rw [inner_neg_left,inner_rep,inner_rep,← integral_neg]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [freqDir_apply,freqDir_apply,real_inner_smul_left,real_inner_smul_right,
    real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ]
  simp [RCLike.inner_apply',Complex.mul_re,Complex.mul_im]
  ring

abbrev Index (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Fin (Module.finrank ℝ E)
def component (i : Index E) (L : Phase E →L[ℝ] E) :=
  (innerSL ℝ (stdOrthonormalBasis ℝ E i)).comp L

def dirs (L : Phase E →L[ℝ] E) (i : Index E) : Family E Ψ :=
  freqDir (component i L)

theorem mixed_acts (L K : Phase E →L[ℝ] E) :
    Acts (Denominator.mixed Finset.univ (dirs L) (dirs K) : Family E Ψ)
      (fun _ z => -⟪L z,K z⟫) := by
  have h := Acts.sum (Ψ := Ψ) Finset.univ
    (fun i : Index E => freqDir_mul (component i L) (component i K))
  apply h.congr
  intro w z
  rw [Finset.sum_neg_distrib]
  apply congrArg Neg.neg
  let b := stdOrthonormalBasis ℝ E
  refine Eq.trans ?_ (b.sum_inner_mul_inner (L z) (K z))
  apply Finset.sum_congr rfl
  intro i _
  change ⟪b i,L z⟫ * ⟪b i,K z⟫ = _
  rw [real_inner_comm (L z)]

theorem lap_acts (L : Phase E →L[ℝ] E) :
    Acts (Denominator.lap Finset.univ (dirs L) : Family E Ψ) (fun _ z => -‖L z‖^2) :=
  (mixed_acts L L).congr (fun _ _ => by rw [real_inner_self_eq_norm_sq])

end
end OnePatch.Angular.Calculus.Realization
