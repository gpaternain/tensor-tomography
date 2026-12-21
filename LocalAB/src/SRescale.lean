import STScale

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

variable (J : (ℝ × Z) ≃L[ℝ] Plane) (ε : ℝ)

def unscale : (Space Z × (ℝ × Z)) →L[ℝ] ((ℝ × Plane) × Plane) :=
  (ε⁻¹ • (K J).toContinuousLinearMap).prodMap J.toContinuousLinearMap

theorem scale_back (he : ε ≠ 0) (z : Space Z × (ℝ × Z)) :
    scale J ε (unscale J ε z) = z := by
  change (ε • (K J).symm (ε⁻¹ • K J z.1), J.symm (J z.2)) = z
  rw [map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_inv_smul₀ he,
      ContinuousLinearEquiv.symm_apply_apply]

theorem unscale_back (he : ε ≠ 0) (z : (ℝ × Plane) × Plane) :
    unscale J ε (scale J ε z) = z := by
  change (ε⁻¹ • K J (ε • (K J).symm z.1), J (J.symm z.2)) = z
  rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, inv_smul_smul₀ he,
      ContinuousLinearEquiv.apply_symm_apply]

/-- Pull the marked path back into the scaled flow, retaining both regular ends. -/
theorem scaled_path {ι : Type} {R : LocalSpray Plane ι} {A : Acceleration Z}
    {γ : ℝ → Space Z × (ℝ × Z)} {O : Set (Space Z × (ℝ × Z))}
    (he : ε ≠ 0)
    (hc : γ 0 = 0)
    (ode : ∀ᶠ t in 𝓝 0, HasDerivAt γ (field A (γ t)) t)
    (reg : ∀ᶠ t in 𝓝 0, t ≠ 0 → γ t ∈ O)
    (hf : ∀ᶠ z in 𝓝 0, scale J ε (R.field ε z) = ε • field A (scale J ε z)) :
    ∃ c : ℝ → (ℝ × Plane) × Plane, c 0 = 0 ∧
      (∀ᶠ t in 𝓝 0, HasDerivAt c (R.field ε (c t)) t) ∧
      ∀ᶠ t in 𝓝 0, t ≠ 0 → c t ∈ scale J ε ⁻¹' O := by
  let d := fun t : ℝ => ε * t
  let c := unscale J ε ∘ γ ∘ d
  have hd (t : ℝ) : HasDerivAt d ε t := by
    simpa [d] using (hasDerivAt_id' t).const_mul ε
  have h0 : c 0 = 0 := by simp [c,d,hc]
  have ht : Tendsto d (𝓝 0) (𝓝 0) := by
    simpa [d] using (hd 0).continuousAt.tendsto
  have hγ : Tendsto γ (𝓝 0) (𝓝 0) := by
    simpa only [hc] using ode.self_of_nhds.continuousAt.tendsto
  have hU : Tendsto (unscale J ε) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (unscale J ε).continuous.tendsto 0
  have ht' : Tendsto c (𝓝 0) (𝓝 0) := hU.comp (hγ.comp ht)
  have hc' (t : ℝ) : scale J ε (c t) = γ (d t) := scale_back J ε he _
  refine ⟨c,h0,?_,?_⟩
  · filter_upwards [ht.eventually ode,ht'.eventually hf] with t h h'
    rw [hc'] at h'
    have hd' := (unscale J ε).hasFDerivAt.comp_hasDerivAt t (h.scomp t (hd t))
    rw [← h', unscale_back J ε he] at hd'
    exact hd'
  · filter_upwards [ht.eventually reg] with t h hn
    rw [mem_preimage,hc']
    exact h (mul_ne_zero he hn)

end SprayPatch

end
end OnePatch.Physical.Geometry.Contour
