import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
/-! Local inversion of the sine substitution on a common neighbourhood of the real origin. -/

namespace OnePatch.Physical.Geometry.Contour
open Filter Set
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

theorem local_inverse_sine {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    ∃ (u : Set ℂ) (g : ℂ → ℂ), IsOpen u ∧ (0 : ℂ) ∈ u ∧ ContDiffOn ℂ ∞ g u ∧
      (∀ z ∈ u, |(g z).im| < ρ/4) ∧
      (∀ᶠ y : ℝ in 𝓝 0, ∃ θ : ℝ, r * Real.sin θ = y ∧ g y = θ) := by
  let f : ℂ → ℂ := fun z => r * Complex.sin z
  have hf : HasStrictDerivAt f (r : ℂ) 0 := by
    simpa using (Complex.hasStrictDerivAt_sin 0).const_mul (r : ℂ)
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h := hf.hasStrictFDerivAt_equiv hr'
  let e := h.toPartialHomeomorph f
  have he : (0 : ℂ) ∈ e.source := h.mem_toPartialHomeomorph_source
  have he0 : e 0 = 0 := by change f 0 = 0; simp [f]
  have hs : e.symm 0 = 0 := by simpa only [he0] using e.left_inv he
  have ht : (0 : ℂ) ∈ e.target := he0 ▸ e.map_source he
  have hcont : ContinuousAt e.symm 0 := e.symm.continuousAt ht
  have ha : ∀ᶠ z in 𝓝 (0 : ℂ), |(e.symm z).im| < ρ/4 :=
    (Complex.continuous_im.continuousAt.comp hcont).abs.eventually
      (gt_mem_nhds (by simp [hs]; positivity))
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ), Complex.cos (e.symm z) ≠ 0 :=
    (Complex.continuous_cos.continuousAt.comp hcont).eventually_ne (by simp [hs])
  obtain ⟨u,hu,ho,h0⟩ := mem_nhds_iff.mp
    ((e.open_target.eventually_mem ht).and (ha.and hb))
  refine ⟨u,e.symm,ho,h0,DifferentiableOn.contDiffOn ?_ ho,
    fun _ hz => (hu hz).2.1,?_⟩
  · intro z hz
    have hd : HasStrictDerivAt e ((r : ℂ) * Complex.cos (e.symm z)) (e.symm z) :=
      (Complex.hasStrictDerivAt_sin _).const_mul (r : ℂ)
    exact (e.hasStrictDerivAt_symm (hu hz).1 (mul_ne_zero hr' (hu hz).2.2) hd).hasDerivAt
      |>.differentiableAt.differentiableWithinAt
  have hm : map (fun t : ℝ => r * Real.sin t) (𝓝 0) = 𝓝 0 := by
    simpa using ((Real.hasStrictDerivAt_sin 0).const_mul r).map_nhds_eq (by simp [hr.ne'])
  rw [← hm,eventually_map]
  have ha' : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) ∈ e.source :=
    Complex.continuous_ofReal.continuousAt.eventually
      (e.open_source.eventually_mem (by simpa using he))
  filter_upwards [ha'] with t ht'
  refine ⟨t,rfl,?_⟩
  rw [Complex.ofReal_mul,Complex.ofReal_sin]
  exact e.left_inv ht'

end
end OnePatch.Physical.Geometry.Contour
