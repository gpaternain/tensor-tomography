import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Topology.Algebra.Order.Floor
namespace OnePatch.Physical.Geometry.Contour.IVP
open Set Filter Metric Topology Function MeasureTheory
open scoped ContDiff NNReal Nat
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {K E F : Type} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Apply a path of operators pointwise to a path of vectors. -/
def pointwise : C(K,E →L[ℝ] F) →L[ℝ] C(K,E) →L[ℝ] C(K,F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun (A : C(K,E →L[ℝ] F)) (c : C(K,E)) =>
        (⟨fun t => A t (c t), A.continuous.clm_apply c.continuous⟩ : C(K,F)))
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun A c d => ContinuousMap.ext fun t => map_add (A t) (c t) (d t))
      (fun r A c => ContinuousMap.ext fun t => map_smul (A t) r (c t)))
    1 (fun A c => by
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      exact fun t => ((A t).le_opNorm (c t)).trans
        (mul_le_mul (A.norm_coe_le_norm t) (c.norm_coe_le_norm t) (norm_nonneg (c t)) (norm_nonneg A)))

omit [CompactSpace K] [NormedSpace ℝ E] [NormedSpace ℝ F] in
def liftPath (g : E → F) (h : Continuous g) (c : C(K,E)) : C(K,F) :=
  ⟨fun t => g (c t), h.comp c.continuous⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem liftPath_continuous (g : E → F) (h : Continuous g) :
    Continuous (liftPath (K := K) g h) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (h.comp continuous_eval)

theorem liftPath_deriv (g : E → F) (h : ContDiff ℝ ∞ g) (c : C(K,E)) :
    HasFDerivAt (liftPath g h.continuous)
      ((pointwise (K := K) (E := E) (F := F)) (liftPath (fderiv ℝ g) (contDiff_infty_iff_fderiv.mp h).2.continuous c)) c := by
  obtain ⟨hg,hd⟩ := contDiff_infty_iff_fderiv.mp h
  let D : C(K,E) → C(K,E →L[ℝ] F) := liftPath (fderiv ℝ g) hd.continuous
  have hD : Continuous D := liftPath_continuous _ _
  rw [HasFDerivAt, hasFDerivAtFilter_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp
    ((hD.tendsto c).eventually (eventually_mem_set.mpr (ball_mem_nhds (D c) hε)))
  filter_upwards [ball_mem_nhds c hr] with d hd'
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro t
  let L : C(K,E) →L[ℝ] E := ContinuousMap.evalCLM ℝ t
  have deriv : ∀ z ∈ ball c r, HasFDerivWithinAt (fun u => g (L u))
      ((D z t).comp L) (ball c r) z := fun z _ =>
    ((hg (L z)).hasFDerivAt.comp z L.hasFDerivAt).hasFDerivWithinAt
  have bound : ∀ z ∈ ball c r, ‖(D z t).comp L - (D c t).comp L‖ ≤ ε := by
    intro z hz
    apply ContinuousLinearMap.opNorm_le_bound _ hε.le
    intro w
    have he : ‖D z t - D c t‖ ≤ ε :=
      ((D z - D c).norm_coe_le_norm t).trans (by
        rw [← dist_eq_norm]; exact (Metric.mem_ball.mp (hb hz)).le)
    exact ((D z t - D c t).le_opNorm (w t)).trans
      (mul_le_mul he (w.norm_coe_le_norm t) (norm_nonneg _) hε.le)
  exact (convex_ball c r).norm_image_sub_le_of_norm_hasFDerivWithin_le' deriv bound
    (mem_ball_self hr) hd'

/-- Superposition by a smooth map is smooth in the uniform norm. -/
theorem liftPath_smooth (g : E → F) (h : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (liftPath (K := K) g h.continuous) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F with
  | zero => simpa using liftPath_continuous (K := K) g h.continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun c => (liftPath_deriv g h c).differentiableAt, by simp, ?_⟩
    have he : fderiv ℝ (liftPath (K := K) g h.continuous) =
        (pointwise (K := K) (E := E) (F := F)) ∘ liftPath (fderiv ℝ g) (contDiff_infty_iff_fderiv.mp h).2.continuous :=
      funext fun c => (liftPath_deriv g h c).fderiv
    rw [he]
    exact (pointwise (K := K) (E := E) (F := F)).contDiff.comp (ih _ (contDiff_infty_iff_fderiv.mp h).2)

end
end OnePatch.Physical.Geometry.Contour.IVP
