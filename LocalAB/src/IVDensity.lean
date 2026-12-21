import BRFlux
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The density in a moving orthonormal frame. -/
namespace OnePatch.RankTwo
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 7600

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (e : OrthonormalBasis ι ℝ E) {g : Frame E}


/-- Compatibility of the frame connection with the Lie bracket
of two frame fields with constant components. -/
def TorsionFree (g : Frame E) : Prop :=
  ∀ x v w, (fderiv ℝ g.σ x (g.σ x v)) w - (fderiv ℝ g.σ x (g.σ x w)) v =
    g.σ x (g.Γ x v w - g.Γ x w v)

def frameJacobian (g : Frame E) (x : E) : ℝ :=
  LinearMap.det (g.σ x).toLinearMap

def frameDensity (g : Frame E) (x : E) : ℝ :=
  |frameJacobian g x|⁻¹

theorem frameJacobian_ne (hinv : ∀ x, (g.σ x).IsInvertible) (x : E) :
    frameJacobian g x ≠ 0 := by
  obtain ⟨A,hA⟩ := hinv x
  rw [frameJacobian,← hA]
  exact A.toLinearEquiv.isUnit_det'.ne_zero

theorem frameDensity_pos (hinv : ∀ x, (g.σ x).IsInvertible) (x : E) :
    0 < frameDensity g x :=
  inv_pos.mpr (abs_pos.mpr (frameJacobian_ne hinv x))

/-- The determinant of a tuple of vectors in a fixed orthonormal basis. -/
def fixedDet [DecidableEq ι] : ContinuousMultilinearMap ℝ (fun _ : ι => E) ℝ where
  toMultilinearMap := e.toBasis.det.toMultilinearMap
  cont := by
    change Continuous fun a : ι → E => e.toBasis.det a
    simp_rw [Basis.det_apply]
    apply Continuous.matrix_det
    exact continuous_pi fun i => continuous_pi fun j => by
      simp only [Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply]
      exact continuous_const.inner (continuous_apply j)

theorem fixedDet_eq [DecidableEq ι] (A : E →L[ℝ] E) :
    fixedDet e (fun i => A (e i)) = LinearMap.det A.toLinearMap := by
  change e.toBasis.det (A.toLinearMap ∘ e.toBasis) = _
  rw [Basis.det_comp, Basis.det_self, mul_one]

theorem frameJacobian_smooth [FiniteDimensional ℝ E] (hσ : ContDiff ℝ ∞ g.σ) :
    ContDiff ℝ ∞ (frameJacobian g) := by
  classical
  let b := stdOrthonormalBasis ℝ E
  have he : frameJacobian g = fixedDet b ∘ (fun x i => g.σ x (b i)) :=
    funext fun x => (fixedDet_eq b _).symm
  rw [he]
  exact (fixedDet b).contDiff.comp (contDiff_pi.mpr fun i => hσ.clm_apply contDiff_const)

theorem frameDensity_smooth [FiniteDimensional ℝ E] (hσ : ContDiff ℝ ∞ g.σ)
    (hinv : ∀ x, (g.σ x).IsInvertible) :
    ContDiff ℝ ∞ (frameDensity g) := by
  have hf := frameJacobian_smooth hσ
  have ha : ContDiff ℝ ∞ (fun x => |frameJacobian g x|) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    rcases lt_or_gt_of_ne (frameJacobian_ne hinv x) with hn | hp
    · refine hf.neg.contDiffAt.congr_of_eventuallyEq ?_
      exact (hf.continuous.continuousAt.eventually (gt_mem_nhds hn)).mono
        fun _ hy => abs_of_neg hy
    · refine hf.contDiffAt.congr_of_eventuallyEq ?_
      exact (hf.continuous.continuousAt.eventually (lt_mem_nhds hp)).mono
        fun _ hy => abs_of_pos hy
  exact ha.inv (fun x => abs_ne_zero.mpr (frameJacobian_ne hinv x))

end
end OnePatch.RankTwo

