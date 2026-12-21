import ConeAcceleration
import ConeMatrix

/-! A quadratic correction to the nonlevel coordinates. Working with
the diagonal only avoids imposing a torsion condition on the input
frame. The symmetric Christoffel symbol is recovered by polarization. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology OnePatch.Boundary OnePatch.RankTwo
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 160000

variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace NormalTail

def quad (B : E →L[ℝ] Y) (K : E →L[ℝ] E →L[ℝ] Y) (p x : E) : Y :=
  B (x-p) + (1/2 : ℝ) • K (x-p) (x-p)

variable (B : E →L[ℝ] Y) (K : E →L[ℝ] E →L[ℝ] Y) (p : E)

theorem smooth : ContDiff ℝ ∞ (quad B K p) := by
  have h : ContDiff ℝ ∞ (fun x => x - p) := contDiff_id.sub contDiff_const
  exact (B.contDiff.comp h).add (((K.contDiff.comp h).clm_apply h).const_smul _)

theorem center : quad B K p p = 0 := by simp [quad]

theorem step (x v : E) :
    fderiv ℝ (quad B K p) x v =
      B v + (1/2 : ℝ) • (K (x-p) v + K v (x-p)) := by
  have d := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const p
  have h := (B.hasFDerivAt.comp x d).add
    (((K.hasFDerivAt.comp x d).clm_apply d).const_smul (1/2 : ℝ))
  change HasFDerivAt (quad B K p) _ x at h
  rw [h.fderiv]
  rfl

theorem jet : HasFDerivAt (quad B K p) B p := by
  have h := ((smooth B K p).differentiable (by simp) p).hasFDerivAt
  convert h using 1
  ext v
  simp [step]

/-- Differentiate along the frame, retaining the derivative of the
frame itself. The two Hessian terms coincide on the diagonal. -/
theorem moving (σ : E → E →L[ℝ] E) (hs : DifferentiableAt ℝ σ p) (u : E) :
    fderiv ℝ (fun x => fderiv ℝ (quad B K p) x (σ x u)) p (σ p u) =
      B (fderiv ℝ σ p (σ p u) u) + K (σ p u) (σ p u) := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) p).sub_const p
  have hv := hs.hasFDerivAt.clm_apply (hasFDerivAt_const u p (𝕜 := ℝ))
  have h := (B.hasFDerivAt.comp p hv).add
    ((((K.hasFDerivAt.comp p hd).clm_apply hv).add
      ((K.hasFDerivAt.comp p hv).clm_apply hd)).const_smul (1/2 : ℝ))
  simp_rw [step]
  simp only [Function.comp_apply,id_eq] at h
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.zero_apply,map_zero,
    zero_add,add_zero,sub_self,ContinuousLinearMap.id_apply,ContinuousLinearMap.smul_apply]
  module

variable (g : Frame E)

/-- Pull the original acceleration back to base vectors by the inverse
frame. The sign is the one needed to cancel it in the new coordinates. -/
def correction : E →L[ℝ] E →L[ℝ] Y :=
  let L := (g.σ p).inverse
  let A := (ContinuousLinearMap.compL ℝ E E E (g.σ p)).comp (g.Γ p)
    - (fderiv ℝ g.σ p).comp (g.σ p)
  let P := (ContinuousLinearMap.compL ℝ E E Y B).comp A
  ((ContinuousLinearMap.compL ℝ E E Y).flip L).comp (P.comp L)

theorem correction_apply (hi : (g.σ p).IsInvertible) (u v : E) :
    correction B p g (g.σ p u) (g.σ p v) =
      B (g.σ p (g.Γ p u v) - fderiv ℝ g.σ p (g.σ p u) v) := by
  have e (x : E) : (g.σ p).inverse (g.σ p x) = x := hi.inverse_apply_eq.mpr rfl
  simp only [correction,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply,ContinuousLinearMap.sub_apply,e]

theorem cancel (hs : DifferentiableAt ℝ g.σ p) (hi : (g.σ p).IsInvertible) (u : E) :
    fderiv ℝ (fun x => fderiv ℝ (quad B (correction B p g) p) x (g.σ x u)) p (g.σ p u) =
    fderiv ℝ (quad B (correction B p g) p) p (g.σ p (g.Γ p u u)) := by
  rw [moving B _ p _ hs,correction_apply B p g hi,(jet B _ p).fderiv,map_sub]
  abel

end NormalTail
end
end OnePatch.Physical.Geometry.Contour
