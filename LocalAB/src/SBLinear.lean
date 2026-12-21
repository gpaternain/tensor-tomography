import SCPrimitive

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry

open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6500

namespace BoundaryJet
open OnePatch.Projection OnePatch.Ray

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Factor a multilinear form through the quotient by the tangent hyperplane
one argument at a time. No restriction on the remaining directions enters. -/
theorem normal_only {n : ℕ} (L : E →L[ℝ] ℝ) (e : E) (he : L e = 1)
    (A : E [×n]→L[ℝ] ℝ) (hn : A (fun _ => e) = 0)
    (ht : ∀ (m : Fin n → E) (i : Fin n), L (m i) = 0 → A m = 0) : A = 0 := by
  classical
  have aux (s : Finset (Fin n)) (m : Fin n → E) (hm : ∀ i ∉ s, m i = e) : A m = 0 := by
    induction s using Finset.induction_on generalizing m with
    | empty =>
      have eq : m = fun _ => e := funext fun i => hm i (by simp)
      rwa [eq]
    | @insert i s hi ih =>
      have h₁ : A (update m i e) = 0 := by
        apply ih
        intro j hj
        by_cases h : j = i
        · subst j; exact update_self _ _ _
        · rw [update_of_ne h]
          exact hm j (by simp [h,hj])
      have h₂ := ht (update m i (m i - L (m i) • e)) i (by
        simp [map_sub,map_smul,he])
      rw [A.map_update_sub,A.map_update_smul,h₁,smul_zero,sub_zero,update_eq_self] at h₂
      exact h₂
  ext m
  exact aux Finset.univ m (by simp)

end BoundaryJet

end
end OnePatch.Physical.Geometry.Contour
