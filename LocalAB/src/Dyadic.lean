import Gaussian
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Convert two-sided dyadic L² growth into an integrable polynomial
weight, then apply the Gaussian inverse-transform support criterion. -/

open Real MeasureTheory Filter Set Topology
namespace OnePatch.Dyadic
noncomputable section

def shell (j : ℕ) := {η : ℝ | 2^j ≤ |η| ∧ |η| ≤ 2^(j+1)}

def weight (k : ℕ) (η : ℝ) := ((1 + |η|)^(k+1))⁻¹

private theorem shell_compact (j : ℕ) : IsCompact (shell j) := by
  apply (isCompact_Icc (a := -((2 : ℝ)^(j+1))) (b := 2^(j+1))).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_id.abs).inter
      (isClosed_le continuous_id.abs continuous_const)
  · exact fun _ h => abs_le.mp h.2

private theorem cover : Icc (-1 : ℝ) 1 ∪ (⋃ j, shell j) = univ := by
  apply eq_univ_of_forall
  intro η
  rcases le_total |η| 1 with h | h
  · exact Or.inl (abs_le.mp h)
  obtain ⟨j,h₁,h₂⟩ := exists_nat_pow_near h (by norm_num : (1:ℝ) < 2)
  exact Or.inr (mem_iUnion.mpr ⟨j,h₁,h₂.le⟩)

theorem weight_pos (k : ℕ) (η : ℝ) : 0 < weight k η := by
  unfold weight
  positivity

private theorem shell_weight (k j : ℕ) {η : ℝ} (h : η ∈ shell j) :
    weight k η ^ 2 ≤ (((2:ℝ)^j)^(k+1))⁻¹ := by
  have hh : (2:ℝ)^j ≤ 1+|η| := h.1.trans (le_add_of_nonneg_left zero_le_one)
  have h₁ : weight k η ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
  rw [sq]
  apply (mul_le_of_le_one_left (weight_pos k η).le h₁).trans
  simpa only [weight,one_div] using
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hh (k+1))

variable {W : Type*} [NormedAddCommGroup W]

/-- Only continuity of K and polynomial shell bounds are needed.
A single geometric series dominates the weighted square integrals. -/
theorem weighted {K : ℝ → W} (hc : Continuous K) {C : ℝ} {k : ℕ}
    (hg : ∀ j : ℕ, (∫ η in shell j, ‖K η‖^2) ≤ C * ((2:ℝ)^j)^k) :
    Integrable (fun η => (weight k η * ‖K η‖)^2) := by
  let f (η : ℝ) := (weight k η * ‖K η‖)^2
  have hw : Continuous (weight k) :=
    ((continuous_const.add continuous_id.abs).pow (k+1)).inv₀ (fun _ => by positivity)
  have hf : Continuous f := (hw.mul hc.norm).pow 2
  rw [← integrableOn_univ,← cover]
  apply IntegrableOn.union (hf.continuousOn.integrableOn_compact isCompact_Icc)
  apply integrableOn_iUnion_of_summable_integral_norm
    (fun j => hf.continuousOn.integrableOn_compact (shell_compact j))
  have hs : Summable (fun j : ℕ => C * (1/2 : ℝ)^j) :=
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun j => ?_) hs
  let c := (((2:ℝ)^j)^(k+1))⁻¹
  have hi : IntegrableOn (fun η => ‖f η‖) (shell j) :=
    (hf.continuousOn.integrableOn_compact (shell_compact j)).norm
  have hi' : IntegrableOn (fun η => c * ‖K η‖^2) (shell j) :=
    (continuous_const.mul (hc.norm.pow 2)).continuousOn.integrableOn_compact (shell_compact j)
  calc
    _ ≤ ∫ η in shell j, c * ‖K η‖^2 := by
      apply setIntegral_mono_on hi hi' (shell_compact j).measurableSet
      intro η hη
      change ‖(weight k η * ‖K η‖)^2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
      exact mul_le_mul_of_nonneg_right (shell_weight k j hη) (sq_nonneg _)
    _ ≤ c * (C * ((2:ℝ)^j)^k) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hg j) (by unfold c; positivity)
    _ = C * (1/2 : ℝ)^j := by
      unfold c
      rw [pow_succ,one_div,inv_pow]
      field_simp
      exact mul_assoc _ _ _

variable [NormedSpace ℂ W] {μ : Measure ℝ} {T : ℝ}

theorem contour_continuous (d : Gaussian.Data W μ T) (ht : 0 < T) : Continuous d.K := by
  rw [continuous_iff_continuousAt]
  intro x
  have ha := d.amplitude
  have hz := d.point
  unfold Gaussian.Data.K
  apply continuousAt_of_dominated _ _ (d.integrable.norm.const_mul (exp (T*(|x|+1))))
  · exact Eventually.of_forall fun _ => by fun_prop
  · refine Eventually.of_forall fun η => ?_
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with η hη
    refine Eventually.of_forall fun θ => ?_
    rw [norm_smul,Complex.norm_exp]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [exp_le_exp]
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real]
    apply mul_le_mul (d.bound _) _ (norm_nonneg _) ht.le
    rw [← Real.norm_eq_abs]
    rw [Metric.mem_ball,dist_eq_norm] at hη
    linarith [norm_sub_norm_le η x]

theorem support [SFinite μ] [CompleteSpace W] (d : Gaussian.Data W μ T) (hT : 0 < T)
    {C : ℝ} {k : ℕ}
    (hg : ∀ j : ℕ, (∫ η in shell j, ‖d.K η‖^2) ≤ C * ((2:ℝ)^j)^k)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) (hc : Continuous ψ)
    (hs : ∀ t, ψ t ≠ 0 → 2*T ≤ |t|)
    (htest : Integrable (fun η => (‖Gaussian.test ψ η‖ / weight k η)^2)) :
    (∫ η, Gaussian.test ψ η • d.K η) = 0 :=
  Gaussian.weighted_support d hT hψ hc hs (fun η => (weight_pos k η).ne')
    (weighted (contour_continuous d hT) hg) htest

end
end OnePatch.Dyadic

#print axioms OnePatch.Dyadic.weighted
#print axioms OnePatch.Dyadic.support
