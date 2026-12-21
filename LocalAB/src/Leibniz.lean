import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-! The iterated product rule for derivatives of complex-valued
functions of a real variable. -/
namespace OnePatch.Physical.Geometry.Frequency
noncomputable section

private theorem pascal_sum (j : ℕ) (a : ℕ → ℂ) :
    (∑ i ∈ Finset.range (j+1+1), ((j+1).choose i : ℂ) * a i) =
      ∑ i ∈ Finset.range (j+1), (j.choose i : ℂ) * (a (i+1) + a i) := by
  have h : (∑ i ∈ Finset.range (j+1), (j.choose i : ℂ) * a i) =
      (∑ i ∈ Finset.range (j+1), (j.choose (i+1) : ℂ) * a (i+1)) + a 0 := by
    have h₁ := Finset.sum_range_succ' (fun i => (j.choose i : ℂ) * a i) (j+1)
    rw [Finset.sum_range_succ _ (j+1)] at h₁
    simpa only [Nat.choose_succ_self,Nat.choose_zero_right,Nat.cast_zero,Nat.cast_one,
      zero_mul,one_mul,add_zero] using h₁
  rw [Finset.sum_range_succ' _ (j+1)]
  simp only [Nat.choose_succ_succ',Nat.cast_add,add_mul,mul_add,Finset.sum_add_distrib,
    Nat.choose_zero_right,Nat.cast_one,one_mul]
  rw [h,add_assoc]

theorem leibniz (j : ℕ) {f g : ℝ → ℂ}
    (hf : ∀ i : ℕ, Differentiable ℝ (deriv^[i] f))
    (hg : ∀ i : ℕ, Differentiable ℝ (deriv^[i] g)) (η : ℝ) :
    (deriv^[j] (fun t => f t * g t)) η =
      ∑ i ∈ Finset.range (j+1), (j.choose i : ℂ) * (deriv^[i] f) η * (deriv^[j-i] g) η := by
  induction j generalizing η with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',funext ih]
    have hd (i : ℕ) (_ : i ∈ Finset.range (j+1)) :
        HasDerivAt (fun t => (j.choose i : ℂ) * (deriv^[i] f) t * (deriv^[j-i] g) t)
          ((j.choose i : ℂ) * (deriv^[i+1] f) η * (deriv^[j-i] g) η +
           (j.choose i : ℂ) * (deriv^[i] f) η * (deriv^[j-i+1] g) η) η := by
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact (((hf i η).hasDerivAt.const_mul _).mul (hg (j-i) η).hasDerivAt)
    rw [(HasDerivAt.sum hd).deriv]
    let a := fun i => (deriv^[i] f) η * (deriv^[j+1-i] g) η
    have hp := pascal_sum j a
    simp only [a,← mul_assoc] at hp
    rw [hp]
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [show j+1-(i+1) = j-i by omega,show j+1-i = j-i+1 by omega]
    ring

end
end OnePatch.Physical.Geometry.Frequency
