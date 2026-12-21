import KMonomial
import KTailPDE

/-! The finite monomial spray for a rank k+1 tensor. Rescaling the
scalar terms preserves the characteristic field and its speed. -/
namespace OnePatch.Physical.Geometry.Contour
open Frequency Filter Topology Set Metric
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def modifySource (k : ℕ) : Monomial E → Monomial E
  | .source j a h => .source j (fun x => (k:ℂ) * a x) (contDiff_const.mul h)
  | b => b

private theorem keepField (k : ℕ) {j : ℕ} (s : Fin j → Monomial E) (p : E × ℝ) :
    field (modifySource k ∘ s) p = field s p := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  cases s i <;> rfl

private theorem multiplySource (k : ℕ) {j : ℕ} (s : Fin j → Monomial E) (p : E × ℝ) :
    scalar (modifySource k ∘ s) p = (k:ℂ) * scalar s p := by
  rw [scalar,scalar,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  cases s i <;> simp [modifySource,scalarTerm,mul_assoc]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {k : ℕ} {r : ℝ} {F : Space V → ℝ × V → ℂ} {Γ : Acceleration V}
    {B : Space V → Space V [×(k+1)]→L[ℝ] ℂ}

theorem TensorMarkedEquation.real_spray (h : TensorMarkedEquation k r F Γ B) (hr : 0 < r)
    (hg : ContDiff ℝ ∞ Γ) :
    ∃ (j : ℕ) (spray : Fin j → Monomial (Site V)),
      (∀ z : ℝ, ∀ᶠ p in 𝓝 ((0 : Site V),z), (field spray p).1.1.1 = 1) ∧
        RealPDE spray (ball 0 r) (degreeTail k F) := by
  obtain ⟨j,s,hs⟩ := projective_spray hg (ball 0 r)
  refine ⟨j,modifySource k ∘ s,?_,?_⟩
  · intro z
    simpa only [keepField] using hs.speed isOpen_ball (mem_ball_self hr) z
  · intro x hx
    obtain ⟨d,hd⟩ := tensor_slope (B x.1) x.2
    refine ⟨k+1+1,d,?_⟩
    filter_upwards [h.real hx] with t ht
    rw [keepField,multiplySource,(hs x hx t).1,(hs x hx t).2]
    exact ht.trans (hd t)

end
end OnePatch.Physical.Geometry.Contour
