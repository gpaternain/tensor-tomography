import MPLWeight
import Mathlib.MeasureTheory.Function.L2Space

/-! The translation-invariant Schur bound for a Hilbert-space correlation. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Set OnePatch.Physical.Geometry.Contour
open scoped ComplexConjugate InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

variable {p : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem band_schur {k : (Fin p → ℝ) → ℝ}
    (hk : Integrable k) (hc : Continuous k) (hp : ∀ x, 0 ≤ k x)
    (he : ∀ x, k (-x) = k x)
    {f : (Fin p → ℝ) → H} (hf : Integrable (fun x => ‖f x‖^2))
    {A : ((Fin p → ℝ) × (Fin p → ℝ)) → ℂ}
    (ha : ∀ y, ‖A y‖ ≤ k (y.1 - y.2) * ‖⟪f y.2,f y.1⟫_ℂ‖) :
    ‖∫ y, A y ∂(volume.prod volume)‖ ≤ (∫ x, k x) * ∫ x, ‖f x‖^2 := by
  let q := fun y : (Fin p → ℝ) × (Fin p → ℝ) => k (y.1 - y.2) * ‖f y.2‖^2
  have hm : AEStronglyMeasurable q (volume.prod volume) :=
    (hc.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable.snd
  have hi (y : Fin p → ℝ) : (∫ x, q (x,y)) = (∫ x, k x) * ‖f y‖^2 := by
    simp only [q,integral_mul_const,integral_sub_right_eq_self k]
  have hq : Integrable q (volume.prod volume) := by
    refine (integrable_prod_iff' hm).mpr ⟨Eventually.of_forall fun y => ?_,?_⟩
    · exact (hk.comp_sub_right y).mul_const (‖f y‖^2)
    have hn (y : (Fin p → ℝ) × (Fin p → ℝ)) : ‖q y‖ = q y :=
      Real.norm_of_nonneg (mul_nonneg (hp _) (sq_nonneg _))
    simp_rw [hn,hi]
    exact hf.const_mul _
  have hqi : (∫ y, q y ∂(volume.prod volume)) = (∫ x, k x) * ∫ x, ‖f x‖^2 := by
    rw [integral_prod_symm _ hq]
    simp_rw [hi,integral_const_mul]
  refine (norm_integral_le_of_norm_le ((hq.add hq.swap).div_const 2)
    (Eventually.of_forall fun y => ?_)).trans_eq ?_
  · change ‖A y‖ ≤ (q y + q y.swap)/2
    refine (ha y).trans ?_
    have hh := norm_inner_le_norm (𝕜 := ℂ) (f y.2) (f y.1)
    have ht : ‖⟪f y.2,f y.1⟫_ℂ‖ ≤ (‖f y.2‖^2 + ‖f y.1‖^2)/2 := by
      nlinarith [sq_nonneg (‖f y.2‖ - ‖f y.1‖)]
    have he' : k (y.2 - y.1) = k (y.1 - y.2) := by simpa using he (y.1 - y.2)
    refine (mul_le_mul_of_nonneg_left ht (hp _)).trans_eq ?_
    simp only [q,Prod.fst_swap,Prod.snd_swap,he']
    ring
  change (∫ y, (q y + q y.swap)/2 ∂(volume.prod volume)) = _
  have hq' : Integrable (fun y => q y.swap) (volume.prod volume) := hq.swap
  rw [integral_div,integral_add hq hq',integral_prod_swap q,hqi]
  ring

end
end OnePatch.Midpoint
