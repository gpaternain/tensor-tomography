import SGMean
import SCGlobal

/-! Integrate the quadratic source on an ambient smooth flow. Time
is measured from the current point and may have either sign. -/
namespace OnePatch.Physical.Geometry.Contour.Glancing
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Projection OnePatch.Ray
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → RankTwo.Tensor E}

theorem ambient_smooth (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z : E × E => diag (f z.1) z.2) := by
  let L : RankTwo.Tensor E →L[ℝ] E →L[ℝ] (E [×1]→L[ℝ] ℝ) := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (1+1) => E)
    ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let A := (continuousMultilinearCurryFin1 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have he : (fun z : E × E => diag (f z.1) z.2) =
      fun z : E × E => A (L (f z.1) z.2) z.2 :=
    funext fun z => (RankTwo.two _ _).symm
  rw [he]
  have hl : ContDiff ℝ ∞ (fun z : E × E => L (f z.1)) :=
    (ContinuousLinearMap.contDiff (F := E →L[ℝ] (E [×1]→L[ℝ] ℝ)) L).comp
      (hf.comp contDiff_fst)
  have h₁ : ContDiff ℝ ∞ (fun z : E × E => L (f z.1) z.2) :=
    hl.clm_apply contDiff_snd
  have h₂ : ContDiff ℝ ∞ (fun z : E × E => A (L (f z.1) z.2)) :=
    (ContinuousLinearMap.contDiff (F := E →L[ℝ] ℝ) A).comp h₁
  exact h₂.clm_apply contDiff_snd

end

variable {E Q : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : Ray.Family E Q} {f : E → RankTwo.Tensor E}

def integrate (f : E → RankTwo.Tensor E) (φ : ℝ × (E × E) → E × E) (p : ℝ × (E × E)) :=
  ∫ t in (0:ℝ)..p.1, diag (f (φ (t,p.2)).1) (φ (t,p.2)).2

theorem integrate_smooth (hf : ContDiff ℝ ∞ f)
    {φ : ℝ × (E × E) → E × E} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (integrate f φ) := by
  let F := fun p : ℝ × (E × E) => diag (f (φ p).1) (φ p).2
  have hF : ContDiff ℝ ∞ F := (ambient_smooth hf).comp hφ
  have he : integrate f φ = fun p => p.1 • mean F p := by
    funext p
    change _ = p.1 • (∫ t in (0:ℝ)..1, F (p.1*t,p.2))
    rw [intervalIntegral.smul_integral_comp_mul_left (fun s => F (s,p.2)),mul_zero,mul_one]
    rfl
  rw [he]
  exact contDiff_fst.smul (mean_smooth hF)

/-- Both endpoints give the same value for the primitive when the
integral on the full chord vanishes. -/
theorem endpoint_value (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hz : ray γ (Ray.eval f) = 0)
    {φ : ℝ × (E × E) → E × E} {z : E × E} {q : Q} {t d : ℝ}
    (hd : d = -t ∨ d = γ.len q - t)
    (hφ : ∀ s ∈ uIcc 0 d, φ (s,z) = rayPoint γ q (s+t)) :
    -integrate f φ (d,z) = ∫ r in (0:ℝ)..t, Ray.eval f (γ.path q r) := by
  let F := fun r => Ray.eval f (γ.path q r)
  have he : integrate f φ (d,z) = ∫ r in t..(d+t), F r := by
    change (∫ s in (0:ℝ)..d, diag (f (φ (s,z)).1) (φ (s,z)).2) = _
    have eq := intervalIntegral.integral_comp_add_right F (a := 0) (b := d) t
    rw [zero_add] at eq
    rw [← eq]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [hφ s hs]
    rfl
  rw [he]
  have hi (a b : ℝ) : IntervalIntegrable F MeasureTheory.volume a b :=
    (hc q).intervalIntegrable a b
  have h := intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t (d+t))
  have h0 : (∫ r in (0:ℝ)..(d+t), F r) = 0 := by
    rcases hd with rfl|rfl
    · rw [neg_add_cancel,intervalIntegral.integral_same]
    · rw [sub_add_cancel]
      exact congrFun hz q
  rw [h0] at h
  exact (eq_neg_of_add_eq_zero_left h).symm

end
end OnePatch.Physical.Geometry.Contour.Glancing
