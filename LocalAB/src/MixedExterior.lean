import RealSpray
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Holomorphy survives real horizontal differentiation. The proof uses the
symmetry of the joint real Hessian and differentiates complex linearity. -/
namespace OnePatch.Physical.Geometry.Contour
open Filter Topology Set
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → ℂ → ℂ} {O : Set E}

theorem horizontal_holomorphic {S : Set ℂ} (ho : IsOpen O) (hs : IsOpen S)
    (h2 : ∀ x ∈ O, ∀ z ∈ S, ContDiffAt ℝ 2 (Function.uncurry H) (x,z))
    (ha : ∀ x ∈ O, ∀ z ∈ S, DifferentiableAt ℂ (H x) z)
    {x : E} (hx : x ∈ O) (v : E) {z : ℂ} (hz : z ∈ S) :
    DifferentiableAt ℂ (fun t => fderiv ℝ (fun y => H y t) x v) z := by
  let F := Function.uncurry H
  let D := fderiv ℝ F
  let D₂ := fderiv ℝ D (x,z)
  have dD : DifferentiableAt ℝ D (x,z) :=
    ((h2 x hx z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have sym := (h2 x hx z hz).isSymmSndFDerivAt (by simp)
  have hd : HasFDerivAt (fun t => fderiv ℝ (fun y => H y t) x v)
      ((ContinuousLinearMap.apply ℝ ℂ (v,(0:ℂ))).comp
        (D₂.comp (ContinuousLinearMap.inr ℝ E ℂ))) z := by
    apply ((ContinuousLinearMap.apply ℝ ℂ (v,(0:ℂ))).hasFDerivAt.comp z
      (dD.hasFDerivAt.comp z (hasFDerivAt_prodMk_right x z))).congr_of_eventuallyEq
    filter_upwards [hs.eventually_mem hz] with t ht
    have df : DifferentiableAt ℝ F (x,t) := (h2 x hx t ht).differentiableAt (by norm_num)
    have e := (df.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)).fderiv
    change fderiv ℝ (fun y => H y t) x = (D (x,t)).comp (ContinuousLinearMap.inl ℝ E ℂ) at e
    rw [e]
    rfl
  have hreal (y : E) (hy : y ∈ O) (w : ℂ) : D (y,z) (0,w) = w * D (y,z) (0,1) := by
    have df : DifferentiableAt ℝ F (y,z) := (h2 y hy z hz).differentiableAt (by norm_num)
    have e := (df.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) y z)).fderiv
    change fderiv ℝ (H y) z = (D (y,z)).comp (ContinuousLinearMap.inr ℝ E ℂ) at e
    rw [(ha y hy z hz).fderiv_restrictScalars ℝ] at e
    change ((D (y,z)).comp (ContinuousLinearMap.inr ℝ E ℂ)) w =
      w * ((D (y,z)).comp (ContinuousLinearMap.inr ℝ E ℂ)) 1
    rw [← e]
    change fderiv ℂ (H y) z w = w * fderiv ℂ (H y) z 1
    simpa only [smul_eq_mul,mul_one] using (fderiv ℂ (H y) z).map_smul w (1 : ℂ)
  have dbase (a : ℂ) : HasFDerivAt (fun y => D (y,z) (0,a))
      ((ContinuousLinearMap.apply ℝ ℂ ((0:E),a)).comp
        (D₂.comp (ContinuousLinearMap.inl ℝ E ℂ))) x :=
    (ContinuousLinearMap.apply ℝ ℂ ((0:E),a)).hasFDerivAt.comp x
      (dD.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x z))
  have hw (w : ℂ) : D₂ (v,0) (0,w) = w * D₂ (v,0) (0,1) := by
    have heq : (fun y => D (y,z) (0,w)) =ᶠ[𝓝 x] fun y => w * D (y,z) (0,1) :=
      (ho.eventually_mem hx).mono fun y hy => hreal y hy w
    exact DFunLike.congr_fun ((dbase w).unique
      (((dbase 1).const_mul w).congr_of_eventuallyEq heq)) v
  suffices h : HasDerivAt (fun t => fderiv ℝ (fun y => H y t) x v)
      (D₂ (v,0) (0,1)) z from h.differentiableAt
  rw [hasDerivAt_iff_hasFDerivAt]
  apply hasFDerivAt_of_restrictScalars ℝ hd
  apply ContinuousLinearMap.ext
  intro w
  change w * D₂ (v,0) (0,1) = D₂ (0,w) (v,0)
  exact (hw w).symm.trans (sym (v,0) (0,w))

theorem exterior_of_joint {R T : ℝ} (ho : IsOpen O) (hr : R < T)
    (h2 : ∀ x ∈ O, ∀ z : ℂ, R < ‖z‖ → ContDiffAt ℝ 2 (Function.uncurry H) (x,z))
    (ha : ∀ x ∈ O, ∀ z : ℂ, R < ‖z‖ → DifferentiableAt ℂ (H x) z) :
    Exterior H T O := by
  let S := {z : ℂ | R < ‖z‖}
  have hs : IsOpen S := isOpen_lt continuous_const continuous_norm
  intro x hx z hz
  have hz' : z ∈ S := hr.trans_le hz
  have h : DifferentiableOn ℂ (H x) S := fun t ht => (ha x hx t ht).differentiableWithinAt
  refine ⟨h.analyticOnNhd hs z hz',?_⟩
  intro v
  have hv : DifferentiableOn ℂ (fun t => fderiv ℝ (fun y => H y t) x v) S :=
    fun _ ht => (horizontal_holomorphic ho hs h2 ha hx v ht).differentiableWithinAt
  exact hv.analyticOnNhd hs z hz'

end
end OnePatch.Physical.Geometry.Contour
