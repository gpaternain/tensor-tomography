import PMEnds

/-! A smooth time cutoff between the inner and outer time intervals. -/
namespace OnePatch.Angular.Calculus.Realization
open Function Metric
open scoped ContDiff
noncomputable section

theorem exists_time_cut {s t : ℝ} (hs : 0 < s) (ht : s < t) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ x, θ x ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ x, |x| < s → θ x = 1) ∧ (∀ x, t ≤ |x| → θ x = 0) := by
  have hko : closedBall (0:ℝ) s ⊆ ball 0 t := closedBall_subset_ball ht
  obtain ⟨θ,hθ,_,hR,hK,hO⟩ := smooth_cut_between (isCompact_closedBall _ _) isOpen_ball hko
  refine ⟨θ,hθ,hR,fun x hx => hK x ?_,?_⟩
  · rw [← closure_ball (0:ℝ) hs.ne']
    apply subset_closure
    rwa [mem_ball,Real.dist_eq,sub_zero]
  · intro x hx
    by_contra hn
    have he := hO (show x ∈ support θ from hn)
    rw [mem_ball,Real.dist_eq,sub_zero] at he
    exact (not_lt_of_ge hx) he

end
end OnePatch.Angular.Calculus.Realization
