import AngularUpgrade
/-! Normal convergence and termwise differentiation for complex exponentials.
Here the parameter space can be real or complex. -/

namespace OnePatch.Physical.Geometry.Contour
open Filter Set
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

variable {ι E F 𝕜 : Type} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAlgebra 𝕜 ℂ] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℂ F]
  [IsScalarTower 𝕜 ℂ F] [CompleteSpace F]
  {s : Set E} {L : ι → E →L[𝕜] ℂ} {B : ι → ℝ}

omit [IsRCLikeNormedField 𝕜] [NormedSpace 𝕜 F] [IsScalarTower 𝕜 ℂ F] in
theorem exponential_bound (A : ι → F)
    (hB : ∀ i, ∀ x ∈ s, ‖Complex.exp (L i x)‖ ≤ B i)
    (hsum : Summable fun i => B i * ‖A i‖)
    (x : E) (hx : x ∈ s) :
    Summable fun i => Complex.exp (L i x) • A i := by
  apply Summable.of_norm_bounded _ hsum
  intro i
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hB i x hx) (norm_nonneg _)

theorem smooth_exponential_series (hs : IsOpen s)
    (hB₀ : 0 ≤ B) (hB : ∀ i, ∀ x ∈ s, ‖Complex.exp (L i x)‖ ≤ B i)
    (A : ι → F)
    (hsum : ∀ j : ℕ, Summable fun i => B i * ‖L i‖ ^ j * ‖A i‖) :
    ContDiffOn 𝕜 ∞ (fun x => ∑' i, Complex.exp (L i x) • A i) s := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    refine continuousOn_tsum (f := fun i x => Complex.exp (L i x) • A i)
        (fun i => by fun_prop) (hsum 0) ?_
    intro i x hx
    simp only [norm_smul,pow_zero,mul_one]
    exact mul_le_mul_of_nonneg_right (hB i x hx) (norm_nonneg _)
  | succ n ih =>
    let D : ι → E →L[𝕜] F := fun i => (L i).smulRight (A i)
    have dn : ∀ i, ‖D i‖ ≤ ‖L i‖ * ‖A i‖ := by
      intro i
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      change ‖L i v • A i‖ ≤ _
      rw [norm_smul, mul_right_comm]
      exact mul_le_mul_of_nonneg_right ((L i).le_opNorm v) (norm_nonneg _)
    have ds : ∀ j : ℕ, Summable fun i => B i * ‖L i‖ ^ j * ‖D i‖ := by
      intro j
      apply Summable.of_nonneg_of_le _ _ (hsum (j+1))
      · intro i
        have : 0 ≤ B i := hB₀ i
        positivity
      intro i
      have : 0 ≤ B i := hB₀ i
      rw [pow_succ,← mul_assoc (B i) (‖L i‖ ^ j),mul_assoc (B i * ‖L i‖ ^ j)]
      exact mul_le_mul_of_nonneg_left (dn i) (by positivity)
    have hd : ∀ x ∈ s, HasFDerivAt (fun y => ∑' i, Complex.exp (L i y) • A i)
        (∑' i, Complex.exp (L i x) • D i) x := by
      intro x hx
      refine hasFDerivAt_of_tendstoUniformlyOn
        (f := fun t : Finset ι => fun y => ∑ i ∈ t, Complex.exp (L i y) • A i)
        hs (tendstoUniformlyOn_tsum (f := fun i y => Complex.exp (L i y) • D i) (ds 0) ?_)
        (fun t y _ => HasFDerivAt.sum (A := fun i x => Complex.exp (L i x) • A i)
          (A' := fun i => Complex.exp (L i y) • D i) fun i _ => ?_)
        (fun y hy => (exponential_bound A hB (by simpa using hsum 0) y hy).hasSum) hx
      · intro i y hy
        simp only [pow_zero,mul_one]
        exact (norm_smul_le (Complex.exp (L i y)) (D i)).trans
          (mul_le_mul_of_nonneg_right (hB i y hy) (norm_nonneg (D i)))
      convert ((L i).hasFDerivAt (x := y)).cexp.smul_const (A i) using 1
      ext v
      exact (mul_smul _ _ _).symm
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hs]
    exact ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, (ih D ds).congr fun x hx => (hd x hx).fderiv⟩

end
end OnePatch.Physical.Geometry.Contour
