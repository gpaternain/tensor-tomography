import JMixedIter
import JMixedExp
import JMixedProduct
namespace OnePatch.Midpoint
open Filter Set Metric Complex MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5800
variable {Z F : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

variable [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z]
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Each real joint derivative has growth of at most the corresponding
power of frequency times the uniform bound of the holomorphic factor. -/
theorem mixed_bound {R : ℝ} (hR : 0 < R) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ξ : X) (g : Z → ℂ) (M : ℝ), 0 ≤ M →
      DifferentiableOn ℂ g (ball 0 R) → (∀ z ∈ ball 0 R, ‖g z‖ ≤ M) →
      ∀ y ∈ ball (0 : X × Z) (R/2),
      ‖iteratedFDeriv ℝ n (fun y : X × Z =>
        Complex.exp (2 * ↑Real.pi * I * (⟪ξ,y.1⟫ : ℂ)) * g y.2) y‖ ≤
        C * (1 + ‖ξ‖)^n * M := by
  choose C hC est using fun i => iterated_bound (F := ℂ) (Z := Z)
    (half_lt_self hR) i
  let D := (fun i : ℕ => (n.choose i : ℝ) * (2 * Real.pi)^i * C (n-i))
  let S := Finset.range (n+1)
  have hD (i : ℕ) : 0 ≤ D i := by unfold D; have := hC (n-i); positivity
  refine ⟨1 + ∑ i ∈ S, D i,add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg (fun i _ => hD i)),?_⟩
  intro ξ g M hM hg hm y hy
  let P := ContinuousLinearMap.fst ℝ X Z
  let Q := ContinuousLinearMap.snd ℝ X Z
  have hp : ‖P‖ ≤ 1 := P.opNorm_le_bound one_pos.le fun y => by
    change ‖y.1‖ ≤ 1 * ‖y‖
    rw [one_mul,Prod.norm_def]
    exact le_max_left _ _
  have hq : ‖Q‖ ≤ 1 := Q.opNorm_le_bound one_pos.le fun y => by
    change ‖y.2‖ ≤ 1 * ‖y‖
    rw [one_mul,Prod.norm_def]
    exact le_max_right _ _
  have hy' : Q y ∈ ball 0 (R/2) := by
    rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff] at hy
    exact mem_ball_zero_iff.mpr hy.2
  have hgy := ball_subset_ball (half_lt_self hR).le hy'
  have hs := (complex_contDiff hg).restrict_scalars ℝ
  have hgp : IsOpen (Q ⁻¹' ball 0 R) := isOpen_ball.preimage Q.continuous
  have hgc := hs.comp Q.contDiff.contDiffOn (mapsTo_preimage Q (ball 0 R))
  have hoc : ContDiff ℝ ∞ (oscillation ξ ∘ P) :=
    (oscillation_smooth ξ).comp P.contDiff
  refine (local_product_le hgp hoc.contDiffOn hgc (show y ∈ Q ⁻¹' ball 0 R from hgy) n).trans ?_

  refine le_trans (b := (∑ i ∈ S, D i) * (1 + ‖ξ‖)^n * M) ?_ ?_
  · rw [Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hli : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have he := (derivative_projection isOpen_univ
      (oscillation_smooth ξ).contDiffOn P hp (mem_univ (P y)) i).trans
      (oscillation_bound ξ (P y) i)
    have hv := (derivative_projection isOpen_ball hs Q hq hgy (n-i)).trans
      (est (n-i) g M hM hg hm (Q y) hy')
    have hpow : (1+‖ξ‖)^i ≤ (1+‖ξ‖)^n :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hli
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (he.trans
      (mul_le_mul_of_nonneg_left hpow (by positivity))) (Nat.cast_nonneg _)) hv
      (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold D
    ring
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left one_pos.le) (by positivity)) hM

end
end OnePatch.Midpoint

