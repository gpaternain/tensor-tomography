import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Common angular width via interpolation of the joint Fourier coefficients.
The base dimension m and angular dimension p can be chosen independently. -/

namespace OnePatch.Physical.Geometry.Contour
open Filter Set
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000


variable {m p : ℕ}

abbrev Frequencies (m : ℕ) := Fin m → ℤ

def taxicab (n : Frequencies m) : ℝ := ∑ i, |(n i : ℝ)|

def baseWeight (n : Frequencies m) : ℝ := ∏ i, (1 + |(n i : ℝ)|)

theorem taxicab_nonneg (n : Frequencies m) : 0 ≤ taxicab n :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem baseWeight_pos (n : Frequencies m) : 0 < baseWeight n :=
  Finset.prod_pos (fun _ _ => by positivity)

theorem baseWeight_bound (n : Frequencies m) : 1 + taxicab n ≤ baseWeight n := by
  induction m with
  | zero => simp [taxicab,baseWeight]
  | succ m ih =>
    have h := ih (fun i => n i.succ)
    have h' := mul_nonneg (abs_nonneg (n 0 : ℝ)) (taxicab_nonneg (fun i => n i.succ))
    unfold taxicab baseWeight at *
    rw [Fin.sum_univ_succ,Fin.prod_univ_succ]
    exact le_trans (by linarith only [h'])
      (mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + |(n 0 : ℝ)| by positivity))

private theorem product_sum (f : ℤ → ℝ) (hf : 0 ≤ f) (hs : Summable f) (m : ℕ) :
    Summable fun n : Frequencies m => ∏ i, f (n i) := by
  induction m with
  | zero => exact summable_of_finite_support (Set.toFinite _)
  | succ m ih =>
    apply (Fin.consEquiv (fun _ : Fin (m+1) => ℤ)).summable_iff.mp
    refine (hs.mul_of_nonneg ih hf (fun n => Finset.prod_nonneg (fun i _ => hf (n i)))).congr ?_
    rintro ⟨i,n⟩
    change f i * (∏ j, f (n j)) = ∏ j, f (Fin.cons (α := fun _ : Fin (m+1) => ℤ) i n j)
    rw [Fin.prod_univ_succ]
    simp

private theorem one_d_summable : Summable fun n : ℕ => 1 / (1 + (n:ℝ)) ^ 2 := by
  let f : ℕ → ℝ := fun n => 2 / (1 + (n:ℝ))
  apply summable_of_sum_range_le (c := 2) (fun _ => by positivity)
  intro n
  calc
    _ ≤ ∑ i ∈ Finset.range n, (f i - f (i+1)) := by
      refine Finset.sum_le_sum ?_
      intro i _
      simp only [f, Nat.cast_add, Nat.cast_one]
      field_simp
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith
    _ ≤ 2 := by
      rw [Finset.sum_range_sub']
      simp only [f, Nat.cast_zero, add_zero, div_one]
      exact sub_le_self _ (by positivity)

theorem base_summable (m : ℕ) :
    Summable fun n : Frequencies m => 1 / baseWeight n ^ 2 := by
  have hs : Summable fun n : ℤ => 1 / (1 + |(n:ℝ)|) ^ 2 := by
    apply Summable.of_nat_of_neg <;> simpa using one_d_summable
  refine (product_sum _ (fun _ => by positivity) hs m).congr ?_
  intro n
  rw [Finset.prod_div_distrib,Finset.prod_const_one,Finset.prod_pow]
  rfl

theorem strip_summable (p : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable fun k : Frequencies p => Real.exp (-a * taxicab k) := by
  have h : Summable fun n : ℕ => Real.exp (-a * (n:ℝ)) := by
    simp_rw [mul_comm (-a),Real.exp_nat_mul]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
  have hs : Summable fun k : ℤ => Real.exp (-a * |(k:ℝ)|) := by
    apply Summable.of_nat_of_neg <;> simpa using h
  refine (product_sum _ (fun _ => (Real.exp_pos _).le) hs p).congr ?_
  intro k
  rw [taxicab,Finset.mul_sum,Real.exp_sum]

end
end OnePatch.Physical.Geometry.Contour
