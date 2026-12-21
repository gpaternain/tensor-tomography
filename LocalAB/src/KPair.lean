import AllRanks

/-! The pointwise algebra for integration by parts. In pairing with
a symmetric tensor, averaging over the differentiated slots contributes
no extra factor. The first slot can then be singled out for divergence. -/
namespace OnePatch.AllRanks
open Polarization Covariant
noncomputable section
set_option maxHeartbeats 1900000

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {m k : ℕ} (e : Basis ι ℝ E)

theorem pair_average (B : T E m) {A : T E m} (hs : Symmetric A) :
    pair e A (Symmetrize.average B) = pair e A B := by
  have perm (σ : Equiv.Perm (Fin m)) :
      ∑ i : Fin m → ι, A (e ∘ i) * B ((e ∘ i) ∘ σ) = pair e A B := by
    let L : Equiv.Perm (Fin m → ι) := {
      toFun := fun i => i ∘ σ
      invFun := fun i => i ∘ σ.symm
      left_inv := by intro i; funext j; simp
      right_inv := by intro i; funext j; simp }
    refine Eq.trans ?_ (Equiv.sum_comp L (fun i => A (e ∘ i) * B (e ∘ i)))
    refine Finset.sum_congr rfl fun i _ => ?_
    change A (e ∘ i) * _ = A ((e ∘ i) ∘ σ) * _
    rw [hs]
    rfl
  unfold pair
  simp_rw [Symmetrize.average_apply,mul_left_comm (A _) ((Fintype.card _ : ℝ)⁻¹)]
  rw [← Finset.mul_sum]
  simp_rw [Finset.mul_sum _ _ (A _)]
  rw [Finset.sum_comm]
  simp_rw [perm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]
  rfl

theorem pair_cons (A B : T E (k+1)) :
    pair e A B = ∑ j : Fin k → ι, ∑ i : ι,
      A (Fin.cons (e i) (e ∘ j)) * B (Fin.cons (e i) (e ∘ j)) := by
  let L : ι × (Fin k → ι) ≃ (Fin (k+1) → ι) := Fin.consEquiv (fun _ => ι)
  unfold pair
  rw [← Equiv.sum_comp L (fun i => A (e ∘ i) * B (e ∘ i)),Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have h : e ∘ L (i,j) = Fin.cons (e i) (e ∘ j) := by
    funext x
    refine Fin.cases ?_ (fun y => ?_) x
    · simp [L,Fin.consEquiv]
    · simp [L,Fin.consEquiv]
  rw [h]

theorem pair_ds [FiniteDimensional ℝ E] (g : RankTwo.Frame E) (a : E → T E k)
    (x : E) {f : T E (k+1)} (hs : Symmetric f) :
    pair e f (ds g a x) = ∑ j : Fin k → ι, ∑ i : ι,
      f (Fin.cons (e i) (e ∘ j)) * nabla g a x (Fin.cons (e i) (e ∘ j)) := by
  rw [ds,pair_average e _ hs,pair_cons]

end
end OnePatch.AllRanks

