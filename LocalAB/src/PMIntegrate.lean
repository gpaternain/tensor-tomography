import PMIntCont
import PMFourFull

/-! Integration in one real variable preserves the Schwartz class.
The transform of the marginal is the full transform at zero dual time. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

theorem marginal_synthesis (F : 𝓢(X × ℝ,ℂ)) :
    ∃ G : 𝓢(X,ℂ), ∀ ξ, synthesis (fun x => ∫ s : ℝ, F (x,s)) ξ = G ξ := by
  obtain ⟨H,hH⟩ := pair_synthesis F
  obtain ⟨G,hG⟩ := affine_schwartz H (fun x => (x,0)) (ContinuousLinearMap.inl ℝ X ℝ)
    (0,0) (fun x => by simp) (fun x => norm_fst_le (x,0))
  refine ⟨G,?_⟩
  intro ξ
  have hi : Integrable (fun z : X × ℝ => phase (-z.1) ξ * F z) (volume.prod volume) := by
    haveI : Measure.IsAddHaarMeasure ((volume : Measure X).prod (volume : Measure ℝ)) :=
      Measure.prod.instIsAddHaarMeasure _ _
    apply F.integrable.mono
    · apply Continuous.aestronglyMeasurable
      exact (show Continuous (fun z : X × ℝ => phase (-z.1) ξ) by unfold phase; fun_prop).mul
        F.continuous
    filter_upwards with z
    simp only [norm_mul,phase_norm,one_mul,le_refl]
  rw [← hG, ← hH, Measure.volume_eq_prod]
  have hz (s : ℝ) : phase (-s) 0 = 1 := by simp [phase]
  simp only [hz, mul_one]
  rw [integral_prod _ hi, synthesis]
  apply integral_congr_ae
  filter_upwards with x
  rw [integral_const_mul]

theorem marginal_schwartz (F : 𝓢(X × ℝ,ℂ)) :
    ∃ G : 𝓢(X,ℂ), ∀ x, (∫ s : ℝ, F (x,s)) = G x := by
  obtain ⟨G,hG⟩ := marginal_synthesis F
  let a : X ≃L[ℝ] X := ContinuousLinearEquiv.equivOfInverse
    ((2 * π) • ContinuousLinearMap.id ℝ X)
    ((2 * π)⁻¹ • ContinuousLinearMap.id ℝ X)
    (fun x => inv_smul_smul₀ (show (2 * π : ℝ) ≠ 0 by positivity) x)
    (fun x => smul_inv_smul₀ (show (2 * π : ℝ) ≠ 0 by positivity) x)
  let H : 𝓢(X,ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ a G
  have hH (x : X) : G ((2 * π) • x) = H x := rfl
  have he : 𝓕 (fun x => ∫ s : ℝ, F (x,s)) = ⇑H := by
    funext x
    rw [← hH, ← hG, synthesis_eq, inv_smul_smul₀ (by positivity : (2 * π : ℝ) ≠ 0)]
  refine ⟨(SchwartzMap.fourierTransformCLE ℂ).symm H, ?_⟩
  have hi : Integrable (𝓕 (fun x => ∫ s : ℝ, F (x,s))) := he.symm ▸ H.integrable
  intro x
  rw [SchwartzMap.fourierTransformCLE_symm_apply, ← he,
    (marginal_continuous F).fourier_inversion (marginal_integrable F) hi]

end
end OnePatch.Angular.Calculus.Realization
