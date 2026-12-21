import SIEvolve
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace OnePatch.Physical.Geometry.Contour.Glancing
open Set Filter Topology Function IVP intervalIntegral
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Average in the radial variable along the segment from zero to s. -/
def mean (f : ℝ × E → Y) (z : ℝ × E) : Y := ∫ t in (0:ℝ)..1, f (z.1*t,z.2)

theorem mean_smooth {f : ℝ × E → Y} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (mean f) := by
  let C := fun z : ℝ × E => spaceTime 0 z.1 ((constPath (Y := E)) z.2)
  let H := fun z : ℝ × E => (((0:ℝ),z.1,z.2),(constPath (Y := E)) z.2)
  have hh : ContDiff ℝ ∞ H :=
    ((contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)).prodMk
      ((constPath (Y := E)).contDiff.comp contDiff_snd))
  have hc := (spaceTime_smooth (Y := E)).comp hh
  let u : Window := ⟨1, by norm_num [Window]⟩
  let T : (ℝ × E) → Y :=
    (ContinuousMap.evalCLM ℝ u) ∘ (intPath (Y := Y)) ∘ (liftPath f hf.continuous) ∘ C
  have hl := (liftPath_smooth (K := Window) f hf).comp hc
  have hi := (intPath (Y := Y)).contDiff.comp hl
  have ht : ContDiff ℝ ∞ T :=
    (ContinuousMap.evalCLM ℝ (M := Y) u).contDiff.comp hi
  have he : mean f = T := by
    funext z
    change (∫ t in (0:ℝ)..1, f (z.1*t,z.2)) =
      ∫ t in (0:ℝ)..1, f (spaceTime 0 z.1 ((constPath (Y := E)) z.2) (project t))
    apply intervalIntegral.integral_congr
    intro t ht
    have hm : t ∈ Window := uIcc_subset_Icc (show (0:ℝ) ∈ Window by norm_num [Window]) u.2 ht
    dsimp only
    rw [project_of_mem hm,spaceTime_apply,sub_zero,zero_add]
    rfl
  rw [he]
  exact ht

def normal (g : ℝ × E → Y) (z : ℝ × E) := fderiv ℝ g z (1,0)

omit [CompleteSpace Y] in
theorem normal_smooth {g : ℝ × E → Y} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (normal g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Parameterized Hadamard division in one variable. -/
theorem normal_mean {g : ℝ × E → Y} (hg : ContDiff ℝ ∞ g) (s : ℝ) (y : E) :
    s • mean (normal g) (s,y) = g (s,y) - g (0,y) := by
  change s • (∫ t in (0:ℝ)..1, normal g (s*t,y)) = _
  rw [smul_integral_comp_mul_left (fun r => normal g (r,y)),mul_zero,mul_one]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => g (t,y)) ?_
    (((normal_smooth hg).continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  intro r _
  exact ((hg.differentiable (by simp)) (r,y)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).prodMk (hasDerivAt_const r y))

/-- A smooth map whose symmetrization gives the next derivative after
passing from s to r = s². -/
def next (f : ℝ × E → Y) (z : ℝ × E) : ℝ × E →L[ℝ] Y :=
  (ContinuousLinearMap.fst ℝ ℝ E).smulRight
      ((1/2:ℝ) • mean (normal (normal f)) z) +
    ((fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ ℝ E)).comp (ContinuousLinearMap.snd ℝ ℝ E)

theorem next_smooth {f : ℝ × E → Y} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (next f) :=
  (contDiff_const.smulRight (contDiff_const.smul
    (mean_smooth (normal_smooth (normal_smooth hf))))).add
      (((hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const).clm_comp contDiff_const)

end
end OnePatch.Physical.Geometry.Contour.Glancing
