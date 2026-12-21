import KTensor
import ChristoffelSpray

/-! Real slope polynomials in descending powers. This is the convention
for a polynomial source in the Laurent transform. -/
namespace OnePatch.Physical.Geometry.Contour
open Frequency Filter Topology Set OnePatch.Angular.Calculus.Realization
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

private theorem descending {m : ℕ} {F : ℝ → ℂ} (h : SlopeDegree m F) :
    ∃ d : ℕ → ℂ, ∀ t : ℝ, F t =
      ∑ n ∈ Finset.range (m+1), (t:ℂ)^(((m+1:ℕ):ℤ)-1-n) * d n := by
  induction h with
  | const m c =>
    refine ⟨fun n => if n = m then c else 0, fun t => ?_⟩
    simp [mul_ite]
  | add _ _ i j =>
    obtain ⟨a,ha⟩ := i
    obtain ⟨b,hb⟩ := j
    refine ⟨fun n => a n + b n, fun t => ?_⟩
    simp only [mul_add, Finset.sum_add_distrib, ha,hb]
  | @linear m l G _ ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨fun n => if n < m+1 then (l 1:ℂ) * a n else 0, fun t => ?_⟩
    have hlt : l t = t * l 1 := by
      simpa using l.map_smul t (1:ℝ)
    dsimp only
    rw [ha,hlt,Complex.ofReal_mul,Finset.mul_sum,Finset.sum_range_succ _ (m+1),
      if_neg (lt_irrefl _),mul_zero,add_zero]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [if_pos (Finset.mem_range.mp hn)]
    have he : ((m+1+1:ℕ):ℤ) - 1 - n = ((m+1:ℕ):ℤ) - 1 - n + 1 := by omega
    have hn' : 0 ≤ ((m+1:ℕ):ℤ) - 1 - n := by
      have := Finset.mem_range.mp hn
      omega
    rw [he,← Int.toNat_of_nonneg hn',← Int.natCast_succ,zpow_natCast,zpow_natCast,pow_succ]
    ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem tensor_slope {m : ℕ} (B : Space V [×m]→L[ℝ] ℂ) (u : V) :
    ∃ d : ℕ → ℂ, ∀ t : ℝ, B (fun _ => (1,t,u)) =
      ∑ n ∈ Finset.range (m+1), (t:ℂ)^(((m+1:ℕ):ℤ)-1-n) * d n := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight ((0,1,0) : Space V)
  apply descending (F := fun t => B (fun _ => (1,t,u)))
  have h : (fun t : ℝ => B (fun _ => ((1,0,u) : Space V) + L t)) =
      (fun t : ℝ => B (fun _ => (1,t,u))) := by
    funext t
    congr 1
    funext i
    ext <;> simp [L]
  rw [← h]
  exact SlopeDegree.tensor _ _ _

end
end OnePatch.Physical.Geometry.Contour
