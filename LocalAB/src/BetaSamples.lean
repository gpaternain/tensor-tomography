import SampleSet

/-! The coefficient of the transverse field is measured pointwise in
the Euclidean norm. This avoids any loss depending on the number of
coordinates in the imaginary part estimate. -/
namespace OnePatch.Physical
open Concrete MeasureTheory Transverse Perturbation Model
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {Ω : Set X} {s : Form X ι} {w : Test μ Ω} {h δ B : ℝ}


variable [Fintype ι]

theorem beta_bound {C : ℝ} (b : ι → Coef X) (hc : 0 ≤ C)
    (hb : ∀ x ∈ Ω, ∑ i, ‖(b i).val x‖^2 ≤ C^2) (v : ι → Test μ Ω) :
    ‖∑ i, mult μ Ω (b i) (v i)‖ ≤ C * size v := by
  let u := ∑ i, mult μ Ω (b i) (v i)
  let g := fun x => ∑ i, ‖(v i).val x‖^2
  have hg : Integrable g μ :=
    integrable_finset_sum _ (fun i _ => CoreNorm.finite_sq (v i))
  have hi : ∫ x, g x ∂μ = size v ^ 2 := by
    unfold g
    rw [integral_finset_sum _ (fun i _ => CoreNorm.finite_sq (v i)),size_sq]
    simp_rw [norm_integral]
  have he (x : X) : ‖u.val x‖^2 ≤ C^2 * g x := by
    by_cases hx : x ∈ Ω
    · have hu : u.val x = ∑ i, (b i).val x * (v i).val x := by
        let ev := (LinearMap.proj x : (X → ℂ) →ₗ[ℂ] ℂ).comp (tests μ Ω).subtype
        exact map_sum ev (fun i => mult μ Ω (b i) (v i)) Finset.univ
      rw [hu]
      let z := fun i => (v i).val x
      have hs : ‖∑ i, (b i).val x * (v i).val x‖ ≤ C * size z := by
        apply (norm_sum_le _ _).trans
        simp only [norm_mul]
        apply (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖(b i).val x‖)
          (fun i => ‖z i‖)).trans
        exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).mpr ⟨hc,hb x hx⟩) (size_nonneg _)
      apply (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans_eq
      rw [mul_pow, size_sq]
    · rw [vanishes u hx, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  apply (sq_le_sq₀ (norm_nonneg u) (mul_nonneg hc (size_nonneg _))).mp
  rw [norm_integral, mul_pow, ← hi, ← integral_const_mul]
  exact integral_mono (CoreNorm.finite_sq u) (hg.const_mul _) he

end
end OnePatch.Physical
