import IVVolume
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Brackets of fields of constant frame components and the
scalar Koszul formula, used to construct the Levi-Civita connection. -/

namespace OnePatch.RankTwo
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 7600

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ : E → E →L[ℝ] E}


def frameBracket (σ : E → E →L[ℝ] E) (x v w : E) : E :=
  (σ x).inverse ((fderiv ℝ σ x (σ x v)) w - (fderiv ℝ σ x (σ x w)) v)

theorem bracket_flip (σ : E → E →L[ℝ] E) (x v w : E) :
    frameBracket σ x w v = -frameBracket σ x v w := by
  simp only [frameBracket,map_sub,neg_sub]

theorem bracket_add_one (σ : E → E →L[ℝ] E) (x v w u : E) :
    frameBracket σ x (v+w) u = frameBracket σ x v u + frameBracket σ x w u := by
  simp only [frameBracket,map_add,map_sub,ContinuousLinearMap.add_apply]
  abel

theorem bracket_add_two (σ : E → E →L[ℝ] E) (x v w u : E) :
    frameBracket σ x v (w+u) = frameBracket σ x v w + frameBracket σ x v u := by
  simp only [frameBracket,map_add,map_sub,ContinuousLinearMap.add_apply]
  abel

theorem bracket_scale_one (σ : E → E →L[ℝ] E) (x : E) (r : ℝ) (v w : E) :
    frameBracket σ x (r • v) w = r • frameBracket σ x v w := by
  simp only [frameBracket,map_smul,map_sub,ContinuousLinearMap.smul_apply,smul_sub]

theorem bracket_scale_two (σ : E → E →L[ℝ] E) (x : E) (r : ℝ) (v w : E) :
    frameBracket σ x v (r • w) = r • frameBracket σ x v w := by
  simp only [frameBracket,map_smul,map_sub,ContinuousLinearMap.smul_apply,smul_sub]

/-- In a moving orthonormal frame the connection pairing has no derivatives
of the metric coefficients. -/
def frameKoszul (σ : E → E →L[ℝ] E) (x v w u : E) : ℝ :=
  (⟪u,frameBracket σ x v w⟫ - ⟪v,frameBracket σ x w u⟫ + ⟪w,frameBracket σ x u v⟫) / 2

def koszulForm (σ : E → E →L[ℝ] E) (x v w : E) : E →ₗ[ℝ] ℝ where
  toFun := frameKoszul σ x v w
  map_add' := by
    intro u t
    simp only [frameKoszul,bracket_add_one,bracket_add_two,inner_add_left,inner_add_right]
    ring
  map_smul' := by
    intro r u
    simp only [frameKoszul,bracket_scale_one,bracket_scale_two,real_inner_smul_left,
      real_inner_smul_right,RingHom.id_apply,smul_eq_mul]
    ring

theorem frameBracket_smooth [FiniteDimensional ℝ E]
    (hσ : ContDiff ℝ ∞ σ) (hinv : ∀ x, (σ x).IsInvertible) (v w : E) :
    ContDiff ℝ ∞ (fun x => frameBracket σ x v w) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hi : ContDiff ℝ ∞ (fun x => (σ x).inverse) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      (hinv x).contDiffAt_map_inverse.comp x hσ.contDiffAt
  have hd := (contDiff_infty_iff_fderiv.mp hσ).2
  exact hi.clm_apply (((hd.clm_apply (hσ.clm_apply contDiff_const)).clm_apply contDiff_const).sub
    ((hd.clm_apply (hσ.clm_apply contDiff_const)).clm_apply contDiff_const))

theorem frameKoszul_smooth [FiniteDimensional ℝ E]
    (hσ : ContDiff ℝ ∞ σ) (hinv : ∀ x, (σ x).IsInvertible) (v w u : E) :
    ContDiff ℝ ∞ (fun x => frameKoszul σ x v w u) := by
  exact (((contDiff_const.inner ℝ (frameBracket_smooth hσ hinv v w)).sub
    (contDiff_const.inner ℝ (frameBracket_smooth hσ hinv w u))).add
      (contDiff_const.inner ℝ (frameBracket_smooth hσ hinv u v))).div_const 2

end
end OnePatch.RankTwo

