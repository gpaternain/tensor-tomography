import JetBounds
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform bounds on the iterated derivatives of smooth coefficients on a
fixed ball. Applying one derivative in a fixed direction costs its norm. -/
namespace OnePatch.Physical.Geometry.Pullback
open Concrete Set
open scoped ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Ω D : Set X} {z : Y} {L : X →L[ℝ] Y} {f : Coef Y}
  {n : ℕ} {M C σ : ℝ}

structure Bounds (f : Coef Y) (C : ℝ) (n : ℕ) (M : ℝ) : Prop where
  pos : 0 ≤ M
  bound : ∀ j ≤ n, ∀ y : Y, ‖y‖ ≤ C → ‖iteratedFDeriv ℝ j f.val y‖ ≤ M

theorem Bounds.mono (p : Bounds f C n M) {K : ℝ} (hk : M ≤ K) : Bounds f C n K :=
  ⟨p.pos.trans hk,fun j hj y hy => (p.bound j hj y hy).trans hk⟩

theorem Bounds.value (p : Bounds f C n M) {y : Y} (hy : ‖y‖ ≤ C) : ‖f.val y‖ ≤ M := by
  simpa only [norm_iteratedFDeriv_zero] using p.bound 0 (Nat.zero_le _) y hy

theorem Bounds.step (p : Bounds f C (n+1) M) (v : Y) :
    Bounds (dc v f) C n (‖v‖*M) := by
  refine ⟨mul_nonneg (norm_nonneg _) p.pos,?_⟩
  intro j hj y hy
  let e := ContinuousLinearMap.apply ℝ ℂ v
  have he : ‖e‖ ≤ ‖v‖ := by
    refine e.opNorm_le_bound (norm_nonneg v) ?_
    intro l
    rw [mul_comm]
    exact l.le_opNorm v
  have hd := (contDiff_infty.mp ((coeff_smooth f).fderiv_right (m := ∞) (by simp)) j).contDiffAt (x := y)
  change ‖iteratedFDeriv ℝ j (e ∘ fderiv ℝ f.val) y‖ ≤ _
  rw [e.iteratedFDeriv_comp_left hd (i := j) le_rfl]
  refine (e.norm_compContinuousMultilinearMap_le _).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul he (p.bound (j+1) (Nat.succ_le_succ hj) y hy)
    (norm_nonneg _) (norm_nonneg _)

theorem Bounds.diff (p : Bounds f C (n+1) M) {y : Y} (hy : ‖y‖ ≤ C) :
    ‖f.val y - f.val 0‖ ≤ M * ‖y‖ := by
  have h (u : Y) (hu : u ∈ Metric.closedBall (0:Y) C) : ‖fderiv ℝ f.val u‖ ≤ M := by
    rw [Metric.mem_closedBall,dist_zero_right] at hu
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ),norm_iteratedFDeriv_fderiv]
    exact p.bound _ (Nat.succ_le_succ (Nat.zero_le _)) u hu
  have h₀ := Metric.mem_closedBall_self (x := (0:Y)) ((norm_nonneg y).trans hy)
  have hy' : y ∈ Metric.closedBall (0:Y) C := by
    rwa [Metric.mem_closedBall,dist_zero_right]
  simpa only [sub_zero] using (convex_closedBall (0:Y) C).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => diff_of_smooth (coeff_smooth f) x) h h₀ hy'

theorem exists_bounds [FiniteDimensional ℝ Y] (f : Coef Y) (C : ℝ) (n : ℕ) :
    ∃ M, Bounds f C n M := by
  have hb (i : ℕ) : ∃ K, ∀ y : Y, ‖y‖ ≤ C → ‖iteratedFDeriv ℝ i f.val y‖ ≤ K := by
    have hd := (contDiff_infty.mp (coeff_smooth f) i).continuous_iteratedFDeriv (m := i) le_rfl
    obtain ⟨K,hK⟩ := (isCompact_closedBall (0:Y) C).exists_bound_of_continuousOn hd.continuousOn
    refine ⟨K,fun y hy => hK y ?_⟩
    rwa [Metric.mem_closedBall,dist_zero_right]
  induction n with
  | zero =>
    obtain ⟨K,hK⟩ := hb 0
    refine ⟨max 0 K,le_max_left _ _,?_⟩
    intro j hj y hy
    rw [Nat.eq_zero_of_le_zero hj]
    exact (hK y hy).trans (le_max_right _ _)
  | succ n ih =>
    obtain ⟨M,p⟩ := ih
    obtain ⟨K,hK⟩ := hb (n+1)
    refine ⟨max M K,p.pos.trans (le_max_left _ _),?_⟩
    intro j hj y hy
    rcases Nat.eq_or_lt_of_le hj with rfl|h
    · exact (hK y hy).trans (le_max_right _ _)
    · exact (p.bound j (Nat.le_of_lt_succ h) y hy).trans (le_max_left _ _)

end
end OnePatch.Physical.Geometry.Pullback
