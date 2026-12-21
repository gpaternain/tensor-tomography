import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.SmoothSeries

/-! A Banach-valued normal convergence lemma in complex dimension greater than one.
The Cauchy estimate on complex lines controls the full operator norm. -/
namespace OnePatch.Midpoint
open Filter Set Metric
open scoped Topology
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]


theorem cauchy_fderiv_ball {g : E → H} {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hd : DifferentiableOn ℂ g (ball 0 R)) (hg : ∀ z ∈ ball 0 R, ‖g z‖ ≤ C)
    {z : E} (hz : z ∈ ball 0 (R/2)) : ‖fderiv ℂ g z‖ ≤ C / (R/2) := by
  have hz' := mem_ball_zero_iff.mp hz
  have hzR : z ∈ ball 0 R := mem_ball_zero_iff.mpr (by linarith)
  refine ContinuousLinearMap.opNorm_le_bound' _ (by positivity) ?_
  intro v hv
  have hv' := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
  let r := R/2/‖v‖
  have hr : 0 < r := by unfold r; positivity
  let line : ℂ → E := fun w => z + w • v
  have hl : MapsTo line (closedBall 0 r) (ball 0 R) := by
    intro w hw
    have hw' : ‖w‖ ≤ R/2/‖v‖ := by simpa [r] using hw
    rw [mem_ball_zero_iff]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul]
    linarith [(le_div_iff₀ hv').mp hw']
  have hd' : DifferentiableOn ℂ (g ∘ line) (closedBall 0 r) :=
    hd.comp (show Differentiable ℂ line by unfold line; fun_prop).differentiableOn hl
  have ht := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hd'.diffContOnCl_ball (Subset.refl _))
    (fun w hw => hg _ (hl (sphere_subset_closedBall hw)))
  have hl' : HasDerivAt line v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add z)
  have hder : HasDerivAt (g ∘ line) (fderiv ℂ g z v) 0 :=
    (hd.differentiableAt (isOpen_ball.mem_nhds hzR)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl'
      (by simp [line])
  rw [hder.deriv] at ht
  exact ht.trans_eq (by unfold r; rw [div_div_eq_mul_div]; ring)

variable [CompleteSpace H]

theorem normal_series_ball {G : ℕ → E → H} {R : ℝ} {u : ℕ → ℝ}
    (hR : 0 < R) (hu : Summable u) (hn : ∀ n, 0 ≤ u n)
    (hd : ∀ n, DifferentiableOn ℂ (G n) (ball 0 R))
    (hg : ∀ n, ∀ z ∈ ball 0 R, ‖G n z‖ ≤ u n) :
    DifferentiableOn ℂ (fun z => ∑' n, G n z) (ball 0 (R/2)) := by
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  have hs : ball (0 : E) (R/2) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have h0 : Summable (fun n => G n 0) :=
    .of_norm_bounded u hu (fun n => hg n 0 (mem_ball_self hR))
  intro z hz
  have hder := hasFDerivAt_tsum_of_isPreconnected (f := G) (f' := fun n => fderiv ℂ (G n))
    (hu.div_const (R/2)) isOpen_ball
    (convex_ball (0 : E) (R/2)).isPreconnected
    (fun n y hy => ((hd n).differentiableAt (isOpen_ball.mem_nhds (hs hy))).hasFDerivAt)
    (fun n y hy => cauchy_fderiv_ball hR (hn n) (hd n) (hg n) hy)
    (mem_ball_self (by positivity)) h0 hz
  exact hder.differentiableAt.differentiableWithinAt

end
end OnePatch.Midpoint
