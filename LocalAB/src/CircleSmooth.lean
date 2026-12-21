import CircleLinear
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Joint smoothness in base and real frequency follows by restricting the
smooth complex operator exponential to the real frequency axis. -/
namespace OnePatch.Physical.Geometry.Contour
open OnePatch.Laurent.Circle
open scoped BoundedContinuousFunction ContDiff
noncomputable section

set_option maxHeartbeats 1000000

private theorem smooth_pair {T : ℝ} (hT : 0 < T) :
    ContDiff ℂ ∞ (fun p : (ℝ →ᵇ ℂ) × ℂ =>
      (circle hT).R (NormedSpace.exp ℂ ((p.2 * -Complex.I) • multiply hT) p.1)) := by
  have h : ContDiff ℂ ∞ (NormedSpace.exp ℂ :
      ((ℝ →ᵇ ℂ) →L[ℂ] (ℝ →ᵇ ℂ)) → ((ℝ →ᵇ ℂ) →L[ℂ] (ℝ →ᵇ ℂ))) :=
    AnalyticOnNhd.contDiff (fun x _ => NormedSpace.exp_analytic x)
  exact ((circle hT).R.contDiff.comp
    ((h.comp ((contDiff_snd.mul contDiff_const).smul contDiff_const)).clm_apply contDiff_fst))

theorem smooth_transform {T : ℝ} (hT : 0 < T) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : E → ℝ →ᵇ ℂ} (hu : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (fun p : E × ℝ => integral T (U p.1) p.2) := by
  have hi : ContDiff ℝ ∞ (fun p : E × ℝ => (U p.1,(p.2:ℂ))) :=
    (hu.comp contDiff_fst).prodMk (Complex.ofRealCLM.contDiff.comp contDiff_snd)
  have h := ((smooth_pair hT).restrict_scalars ℝ).comp hi
  simp_rw [← transform_apply hT,transform,ContinuousLinearMap.comp_apply]
  exact h

end
end OnePatch.Physical.Geometry.Contour
