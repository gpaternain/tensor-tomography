import KSkew

/-! Moving the connection terms from the test tensor to the data tensor.
This is the contribution of the k indices left after divergence. -/
namespace OnePatch.AllRanks
open Function Covariant
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 190000

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {k : ℕ} (e : OrthonormalBasis ι ℝ E)

private theorem rotate_sum (q : (Fin k → ι) → ι → Fin k → ℝ) :
    (∑ j, ∑ i, ∑ r, q j i r) = ∑ i, ∑ r, ∑ j, q j i r := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem transpose_connection (g : RankTwo.Frame E) (f : E → T E (k+1)) (x : E)
    (d : ℝ) (B : T E k)
    (metric : ∀ v w u, ⟪u,g.Γ x v w⟫ = -⟪w,g.Γ x v u⟫) :
    (∑ j : Fin k → ι, ∑ i, d * f x (Fin.cons (e i) (e ∘ j)) *
        ∑ r, B (update (e ∘ j) r (g.Γ x (e i) (e (j r))))) =
      -∑ j : Fin k → ι, (d * ∑ i, ∑ r,
        f x (Fin.cons (e i) (update (e ∘ j) r (g.Γ x (e i) (e (j r)))))) * B (e ∘ j) := by
  have h (i : ι) (r : Fin k) :
      (∑ j : Fin k → ι, f x (Fin.cons (e i) (e ∘ j)) *
        B (update (e ∘ j) r (g.Γ x (e i) (e (j r))))) =
      -∑ j : Fin k → ι,
        f x (Fin.cons (e i) (update (e ∘ j) r (g.Γ x (e i) (e (j r))))) * B (e ∘ j) :=
    pair_slot e ((f x).curryLeft (e i)) B r (g.Γ x (e i))
      (fun v w => (real_inner_comm w _).trans (metric (e i) v w))
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [rotate_sum,rotate_sum (q := fun j i r =>
    d * (f x (Fin.cons (e i) (update (e ∘ j) r (g.Γ x (e i) (e (j r))))) * B (e ∘ j)))]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum,h,Finset.sum_neg_distrib,← Finset.mul_sum,mul_neg]

end
end OnePatch.AllRanks

