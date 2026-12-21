import JSmoothMeas
import Mathlib.Analysis.Complex.Basic

/-! Smooth dependence of a dominated parameter integral on an open ball.
Measurability in the variable of integration is only needed for the
original function. Directional difference quotients provide it for the
derivatives. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Function Module Metric
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 130000

variable {X Y Z : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {R : ℝ} {F : X → Y → Z}

variable [FiniteDimensional ℝ Y]

private theorem param_diff [CompleteSpace Z]
    (hd : ∀ ξ, ∀ y ∈ ball (0:Y) R, ContDiffAt ℝ ∞ (F ξ) y)
    (hm : ∀ y ∈ ball (0:Y) R, AEStronglyMeasurable (fun ξ => F ξ y) μ)
    (hb : ∀ k : ℕ, ∃ g : X → ℝ, Integrable g μ ∧ ∀ ξ, ∀ y ∈ ball (0:Y) R,
      ‖iteratedFDeriv ℝ k (F ξ) y‖ ≤ g ξ) {y : Y} (hy : y ∈ ball (0:Y) R) :
    HasFDerivAt (fun y => ∫ ξ, F ξ y ∂μ) (∫ ξ, fderiv ℝ (F ξ) y ∂μ) y := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hy)
  obtain ⟨g,hg,hg'⟩ := hb 0
  obtain ⟨G,hG,hG'⟩ := hb 1
  have md (ξ : X) (z : Y) (hz : z ∈ ball (0:Y) R) :
      DifferentiableAt ℝ (F ξ) z := (hd ξ z hz).differentiableAt (by simp)
  have hA : Integrable (fun ξ => F ξ y) μ := hg.mono' (hm y hy) (Eventually.of_forall
    fun ξ => by simpa only [norm_iteratedFDeriv_zero] using hg' ξ y hy)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z ξ => F ξ z) (F' := fun z ξ => fderiv ℝ (F ξ) z) hr ?_ hA
    (param_fderiv_ae hy (fun ξ => md ξ y hy) hm) ?_ hG ?_
  · filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact hm z hz
  · filter_upwards with ξ
    intro z hz
    have hi := hG' ξ z (hr' hz)
    simpa only [← norm_iteratedFDeriv_fderiv (n := 0),norm_iteratedFDeriv_zero] using hi
  · filter_upwards with ξ
    intro z hz
    exact (md ξ z (hr' hz)).hasFDerivAt

theorem smooth_integral_general [CompleteSpace Z]
    (hd : ∀ ξ, ∀ y ∈ ball (0:Y) R, ContDiffAt ℝ ∞ (F ξ) y)
    (hm : ∀ y ∈ ball (0:Y) R, AEStronglyMeasurable (fun ξ => F ξ y) μ)
    (hb : ∀ k : ℕ, ∃ g : X → ℝ, Integrable g μ ∧ ∀ ξ, ∀ y ∈ ball (0:Y) R,
      ‖iteratedFDeriv ℝ k (F ξ) y‖ ≤ g ξ) :
    ContDiffOn ℝ ∞ (fun y => ∫ ξ, F ξ y ∂μ) (ball 0 R) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing Z with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun y hy => (param_diff hd hm hb hy).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun y hy => (param_diff hd hm hb hy).differentiableAt.differentiableWithinAt,
      fun h => by simp at h,?_⟩
    have h : ContDiffOn ℝ n (fun y => ∫ ξ, fderiv ℝ (F ξ) y ∂μ) (ball 0 R) := by
      apply ih (F := fun ξ => fderiv ℝ (F ξ))
      · exact fun ξ y hy => (hd ξ y hy).fderiv_right (by simp)
      · exact fun y hy => param_fderiv_ae hy
          (fun ξ => (hd ξ y hy).differentiableAt (by simp)) hm
      · intro k
        obtain ⟨g,hg,hg'⟩ := hb (k+1)
        refine ⟨g,hg,fun ξ y hy => ?_⟩
        rw [norm_iteratedFDeriv_fderiv]
        exact hg' ξ y hy
    exact h.congr fun y hy => (param_diff hd hm hb hy).fderiv

theorem smooth_integral {F : X → Y → ℂ}
    (hd : ∀ ξ, ∀ y ∈ ball (0:Y) R, ContDiffAt ℝ ∞ (F ξ) y)
    (hm : ∀ y ∈ ball (0:Y) R, AEStronglyMeasurable (fun ξ => F ξ y) μ)
    (hb : ∀ k : ℕ, ∃ g : X → ℝ, Integrable g μ ∧ ∀ ξ, ∀ y ∈ ball (0:Y) R,
      ‖iteratedFDeriv ℝ k (F ξ) y‖ ≤ g ξ) :
    ContDiffOn ℝ ∞ (fun y => ∫ ξ, F ξ y ∂μ) (ball 0 R) :=
  smooth_integral_general hd hm hb

end
end OnePatch.Midpoint
