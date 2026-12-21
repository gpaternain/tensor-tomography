import AngularStrip
import AngleInverse
/-! A single extension in the actual slope variables, smooth in the base.
The real values are supplied by a Fourier representation after periodicization. -/

namespace OnePatch.Physical.Geometry.Contour
open Filter Set
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

variable {m p : ℕ} {r ρ : ℝ}

def realAngles (θ : Fin p → ℝ) : Fin p → ℂ := fun i => θ i

theorem FourierControl.slopeExtension {c : Spectrum m p → ℂ}
    (h : FourierControl ρ c) (hr : 0 < r)
    (w : (Fin m → ℝ) → (Fin p → ℝ) → ℂ)
    (hreal : ∀ x θ, HasSum
      (fun q => Complex.exp (jointPhase q (x, realAngles θ)) • c q)
      (w x (fun i => r * Real.sin (θ i)))) :
    ∃ (u : Set (Fin p → ℂ)) (W : ((Fin m → ℝ) × (Fin p → ℂ)) → ℂ),
      IsOpen u ∧ 0 ∈ u ∧ ContDiffOn ℝ ∞ W (univ ×ˢ u) ∧
      (∀ x, ContDiffOn ℂ ∞ (fun z => W (x,z)) u) ∧
      (∀ᶠ y in 𝓝 (0 : Fin p → ℝ), realAngles y ∈ u ∧ ∀ x, W (x,realAngles y) = w x y) := by
  obtain ⟨v,g,ho,h0,hg,hv,he⟩ := local_inverse_sine hr h.pos
  let u := {z : Fin p → ℂ | ∀ i, z i ∈ v}
  let G : (Fin p → ℂ) → (Fin p → ℂ) := fun z i => g (z i)
  have hu : IsOpen u := by
    unfold u
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => ho.preimage (continuous_apply i)
  have hz : (0 : Fin p → ℂ) ∈ u := fun _ => h0
  have hG : ContDiffOn ℂ ∞ G u := by
    apply contDiffOn_pi.mpr
    intro i
    exact hg.comp (f := fun z : Fin p → ℂ => z i) ((ContinuousLinearMap.proj i : (Fin p → ℂ) →L[ℂ] ℂ).contDiff.contDiffOn)
      (fun _ hx => hx i)
  have hG' : MapsTo G u (polystrip p ρ) := fun _ hz' i => hv _ (hz' i)
  refine ⟨u,fun y => spectrumExtension c (y.1,G y.2),hu,hz,?_,
    fun x => (h.holomorphic x).comp hG hG',?_⟩
  · exact h.joint.comp (contDiffOn_fst.prodMk
      ((hG.restrict_scalars ℝ).comp contDiffOn_snd (fun _ hx => hx.2)))
      (fun _ hx => ⟨mem_univ _, hG' hx.2⟩)
  have hy : ∀ᶠ y in 𝓝 (0 : Fin p → ℝ), realAngles y ∈ u :=
    (show Continuous (realAngles (p := p)) from by unfold realAngles; fun_prop).continuousAt.eventually
      (hu.eventually_mem (by simpa [realAngles,Pi.zero_def] using hz))
  have hn : ∀ᶠ y in 𝓝 (0 : Fin p → ℝ), ∀ i, ∃ θ : ℝ,
      r * Real.sin θ = y i ∧ g (y i) = θ :=
    eventually_all.mpr fun i =>
      (show Tendsto (fun y : Fin p → ℝ => y i) (𝓝 0) (𝓝 0) from
        (continuous_apply i).continuousAt).eventually
        (p := fun t : ℝ => ∃ θ : ℝ, r * Real.sin θ = t ∧ g t = θ) he
  filter_upwards [hy,hn] with y hy' hn'
  choose θ hθ hθ' using hn'
  refine ⟨hy',fun x => ?_⟩
  have hm : G (realAngles y) = realAngles θ := funext hθ'
  rw [hm, spectrumExtension, (hreal x θ).tsum_eq,show (fun i => r * Real.sin (θ i)) = y from
    funext hθ]

end
end OnePatch.Physical.Geometry.Contour
