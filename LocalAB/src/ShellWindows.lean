import FromSpray

/-! Fixed multiplicative frequency windows cover each rescaled dyadic shell.
The Jacobian is paid once, independently of the number of centres. -/
namespace OnePatch.Physical.Geometry.Contour
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1600000

theorem windows {c : ℝ} (hc : 0 < c) :
    ∃ (n : ℕ) (u : Fin n → ℝ), (∀ i, u i ∈ Icc 1 2) ∧
      ∀ t ∈ Icc (1:ℝ) 2, ∃ i, |t / u i - 1| < c := by
  let B := fun u : ℝ => {t : ℝ | |t / u - 1| < c}
  have ho (u : ℝ) : IsOpen (B u) :=
    isOpen_lt (by fun_prop) continuous_const
  have hm (u : ℝ) (hu : u ∈ Icc 1 2) : B u ∈ nhds u := by
    apply (ho u).mem_nhds
    have hn : 0 < u := zero_lt_one.trans_le hu.1
    change |u / u - 1| < c
    rw [div_self hn.ne',sub_self,abs_zero]
    exact hc
  obtain ⟨I,hi,h⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).elim_nhds_subcover B hm
  refine ⟨I.card, fun i => (I.equivFin.symm i).val,
    fun i => hi _ (I.equivFin.symm i).property, ?_⟩
  intro t ht
  obtain ⟨u,hu,ht'⟩ := mem_iUnion₂.mp (h ht)
  refine ⟨I.equivFin ⟨u,hu⟩, ?_⟩
  dsimp only
  rw [Equiv.symm_apply_apply]
  exact ht'

theorem split_shell {c r : ℝ} {n : ℕ} {u : Fin n → ℝ}
    (hc : 0 < c) (hr : 0 < r) (hu : ∀ i, u i ∈ Icc 1 2)
    (hv : ∀ t ∈ Icc (1:ℝ) 2, ∃ i, |t / u i - 1| < c)
    {f : ℝ → ℝ} (hf : Continuous f) (hp : ∀ t, 0 ≤ f t) :
    (∫ t in Icc r (2*r), f t) ≤ 2*r * ∑ i, ∫ z in Ioo (1-c) (1+c), f ((r*u i)*z) := by
  let A := fun i => Ioc ((r*u i)*(1-c)) ((r*u i)*(1+c))
  let g := fun i => (A i).indicator f
  have hu' (i) : 0 < r * u i := mul_pos hr (zero_lt_one.trans_le (hu i).1)
  have hi : IntegrableOn f (Icc r (2*r)) volume := hf.integrableOn_Icc
  have hg (i) (_ : i ∈ Finset.univ) : IntegrableOn (g i) (Icc r (2*r)) volume :=
    Integrable.indicator hi measurableSet_Ioc
  have hab (t : ℝ) (ht : t ∈ Icc r (2*r)) : f t ≤ ∑ i, g i t := by
    obtain ⟨i,hi'⟩ := hv (t/r) ⟨(one_le_div hr).mpr ht.1, (div_le_iff₀ hr).mpr ht.2⟩
    rw [div_div, abs_lt] at hi'
    have hm : t ∈ A i := by
      unfold A
      rw [mem_Ioc, mul_comm (r*u i), mul_comm (r*u i),
        ← lt_div_iff₀ (hu' i), ← div_le_iff₀ (hu' i)]
      constructor <;> linarith only [hi'.1,hi'.2]
    have hn (j) (_ : j ∈ Finset.univ) : 0 ≤ g j t := by
      by_cases h : t ∈ A j
      · exact (hp t).trans_eq (indicator_of_mem h f).symm
      · exact le_of_eq (indicator_of_not_mem h f).symm
    exact (indicator_of_mem hm f).symm.trans_le (Finset.single_le_sum hn (Finset.mem_univ i))
  apply (setIntegral_mono_on hi (integrable_finset_sum _ hg) measurableSet_Icc hab).trans
  rw [integral_finset_sum _ hg, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold g A
  rw [setIntegral_indicator measurableSet_Ioc]
  apply (setIntegral_mono_set hf.integrableOn_Ioc
    (Eventually.of_forall hp) (Eventually.of_forall fun _ h => h.2)).trans
  have hd : 1-c ≤ 1+c := by linarith
  rw [← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hd (hu' i).le),
    ← intervalIntegral.smul_integral_comp_mul_left, intervalIntegral.integral_of_le hd,
    integral_Ioc_eq_integral_Ioo, smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => hp _)
  rw [mul_comm r]
  exact mul_le_mul_of_nonneg_right (hu i).2 hr.le

end
end OnePatch.Physical.Geometry.Contour
