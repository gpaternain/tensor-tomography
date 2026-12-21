import RCellTuple

/-! A fixed exponential growth budget for the jets of all centres.
Only the depth upper bound, the bounded contour trace and its derivative,
and the frequency ceiling enter the estimate. -/
namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter CoreNorm Concrete Recenter Metric Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] {a₀ c q T δ d B A M σ₀ K C₁ K₁ K₂ rank h L : ℝ}
    {E : ι → V}


variable {p : Phase V} {U : CSite V → ℝ →ᵇ ℂ} {i : Index V a₀}

theorem cell_unbuffered_bound (ht : 0 < T) (hc : c ≤ 1/200)
    (hx : p ∈ omega V c c 7) (hB : ∀ x, ‖U x‖ ≤ B) :
    ‖unbuffered T U i p‖ ≤ (T/2*B) * Real.exp (T*R i) := by
  have hr : 0 < R i := lt_of_lt_of_le (by norm_num) (R_ge i)
  have hf : |(place a₀ i.val p.1).2.2.2.2| ≤ 2 * R i := by
    have hu := abs_lt.mp ((mem_Q _ _).mp hx.1).2.2.2.2
    have hv : |p.1.2.2.2.2| ≤ 2 := abs_le.mpr (by constructor <;> linarith only [hu,hc])
    change |R i * p.1.2.2.2.2| ≤ _
    rw [abs_mul,abs_of_pos hr,mul_comm 2]
    exact mul_le_mul_of_nonneg_left hv hr.le
  unfold unbuffered
  apply (complex_bound (half_pos ht) _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs,mul_comm (Real.exp _),← mul_assoc]
  have hb := (norm_nonneg _).trans (hB 0)
  apply mul_le_mul (mul_le_mul_of_nonneg_left (hB _) (by positivity)) _
    (by positivity) (by positivity)
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_left hf (half_pos ht).le).trans_eq (by ring)

theorem cell_jets_bound {k : Coef (Phase V)} (ht : 0 < T) (hc : c ≤ 1/200)
    (ha : a₀ ≤ 1/100) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hE : ∀ j, ‖E j‖ ≤ 1)
    (hx : p ∈ omega V c c 7) (hu : ContDiff ℝ ∞ U)
    (he : k.val =ᶠ[𝓝 p] unbuffered T U i)
    (hb : 0 ≤ B) (hB : ∀ x, ‖U x‖ ≤ B)
    (hD : ∀ v : CSite V, ‖v‖ ≤ 1 → ∀ x, ‖jetTrace U v x‖ ≤ B) :
    ‖jets δ (R i)⁻¹ (baseAxis 1 0) (fun j => baseAxis 0 (E j)) k p‖ ≤
      (Real.sqrt (2+Fintype.card ι) * (T/2*B)) * Real.exp (T*R i) := by
  let C := (T/2*B) * Real.exp (T*R i)
  have h₀ : ‖k.val p‖ ≤ C := he.eq_of_nhds ▸ cell_unbuffered_bound ht hc hx hB
  have hi : 0 < R i := lt_of_lt_of_le (by norm_num) (R_ge i)
  have hr : (R i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [R_ge i])
  have hd (y : ℝ) (b : V) (hy : |y| ≤ 1) (hb : ‖b‖ ≤ 1) :
      ‖CoreNorm.D (R i)⁻¹ (baseAxis y b) k.val p‖ ≤ C := by
    rw [CoreNorm.D,baseAxis_derivative ht hu i he,norm_mul,norm_mul,norm_neg,
      Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hi.le)]
    apply (mul_le_of_le_one_left (norm_nonneg _) hr).trans
    exact cell_unbuffered_bound ht hc hx (hD _
      ((scaledAxis_norm i ha y b).trans (max_le hy hb)))
  rw [mul_assoc]
  apply le_of_sq_le_sq _ (by positivity)
  rw [jets,trio_sq,mul_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2+Fintype.card ι)]
  have he' := pow_le_pow_left₀ (norm_nonneg _) (hd 1 0 (by simp) (by simp)) 2
  have hz := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hd 0 (E j) (by simp) (hE j)) 2)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hz
  exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₀ 2)
    (add_le_add he' ((mul_le_of_le_one_left
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (pow_le_one₀ hδ hδ')).trans hz))).trans_eq
        (by unfold C; ring)

end
end OnePatch.Physical.Geometry.Contour
