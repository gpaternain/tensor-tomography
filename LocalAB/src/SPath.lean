import STimeChange
import SNormalize

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Midpoint OnePatch.Angular.Calculus.Realization
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6500

namespace SprayPatch

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Normalize the speed along the chord and use the transverse coordinate as time. -/
theorem normalize_path {A : Acceleration Z} {x : ℝ → Space Z × Space Z} {a : ℝ}
    {O : Set (Space Z × (ℝ × Z))} (hx : x a = (0,(0,1,0)))
    (hd : ∀ᶠ t in 𝓝 a, HasDerivAt x ((x t).2, A (x t).1 (x t).2 (x t).2) t)
    (hr : ∀ᶠ t in 𝓝 a, t ≠ a → normalize (x t) ∈ O) :
    ∃ γ : ℝ → Space Z × (ℝ × Z), γ 0 = 0 ∧
      (∀ᶠ t in 𝓝 0, HasDerivAt γ (field A (γ t)) t) ∧
      (∀ᶠ t in 𝓝 0, t ≠ 0 → γ t ∈ O) := by
  let u := fun t => (x t).1.2.1
  let v := fun t => (x t).2.2.1
  have hu : u a = 0 := by simp [u,hx]
  have hv : v a ≠ 0 := by simp [v,hx]
  have du : ∀ᶠ t in 𝓝 a, HasDerivAt u (v t) t := by
    filter_upwards [hd] with t ht
    exact (split_deriv (split_deriv (split_deriv ht).1).2).1
  have cv : ∀ᶠ t in 𝓝 a, ContinuousAt v t := by
    filter_upwards [hd] with t ht
    exact ht.continuousAt.snd.snd.fst
  obtain ⟨r,ha,hr'⟩ := invert_clock hu hv du cv
  have ht : Tendsto r (𝓝 0) (𝓝 a) := by
    rw [← ha]
    exact hr'.self_of_nhds.2.2.continuousAt
  refine ⟨(normalize ∘ x) ∘ r,?_,?_,?_⟩
  · simp [ha,hx,normalize]
  · filter_upwards [hr',ht.eventually hd] with t h h'
    have d := (normalize_derivative h' h.2.1).scomp t h.2.2
    rw [inv_smul_smul₀ h.2.1] at d
    exact d
  · filter_upwards [hr',ht.eventually hr] with t h h' hn
    exact h' (fun he => hn (h.1.symm.trans ((congrArg u he).trans hu)))

end SprayPatch

end
end OnePatch.Physical.Geometry.Contour
