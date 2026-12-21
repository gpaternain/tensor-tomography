import AllRanks
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Moving a metric-skew endomorphism from one covariant tensor to
the other in a full contraction. No symmetry of the tensors is needed. -/
namespace OnePatch.AllRanks
open Function Covariant
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 190000

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {k : ℕ} (e : OrthonormalBasis ι ℝ E)

private theorem slot_coordinates (B : T E k) (r : Fin k) (j : Fin k → ι) (v : E) :
    B (update (e ∘ j) r v) = ∑ h : ι, ⟪e h,v⟫ * B (e ∘ update j r h) := by
  let F := B.toContinuousLinearMap (e ∘ j) r
  change F v = _
  rw [← e.sum_repr' v,map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [map_smul,smul_eq_mul,e.sum_repr']
  have he : update (e ∘ j) r (e h) = e ∘ update j r h := by
    funext i
    by_cases hi : i = r
    · subst i; simp
    · simp [hi]
  rw [← he]
  rfl

theorem pair_slot (A B : T E k) (r : Fin k) (L : E →L[ℝ] E)
    (skew : ∀ v w, ⟪L v,w⟫ = -⟪v,L w⟫) :
    ∑ j : Fin k → ι, A (e ∘ j) * B (update (e ∘ j) r (L (e (j r)))) =
      -∑ j : Fin k → ι, A (update (e ∘ j) r (L (e (j r)))) * B (e ∘ j) := by
  let swap := fun p : (Fin k → ι) × ι => (update p.1 r p.2,p.1 r)
  have hi : Involutive swap := by
    intro p
    simp [swap]
  let S : Equiv.Perm ((Fin k → ι) × ι) := ⟨swap,swap,hi,hi⟩
  let G := fun p : (Fin k → ι) × ι =>
    -(⟪e p.2,L (e (p.1 r))⟫ * A (e ∘ update p.1 r p.2) * B (e ∘ p.1))
  have h (j : Fin k → ι) (i : ι) :
      A (e ∘ j) * (⟪e i,L (e (j r))⟫ * B (e ∘ update j r i)) = G (S (j,i)) := by
    simp only [G,S,swap,Equiv.coe_fn_mk,update_self,update_idem,update_eq_self]
    rw [real_inner_comm (L (e (j r))) (e i),skew]
    ring
  simp_rw [slot_coordinates e B r,Finset.mul_sum,h]
  have eq := Equiv.sum_comp S G
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  rw [eq]
  simp_rw [slot_coordinates e A r,Finset.sum_mul,← Finset.sum_neg_distrib]
  rfl

end
end OnePatch.AllRanks

