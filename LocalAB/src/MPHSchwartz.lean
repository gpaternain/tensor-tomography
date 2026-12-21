import MPHInv
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Schwartz slices and angular Fourier inversion on the Euclidean product. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 7000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

section Restrict

variable {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup D]
  [NormedSpace ℝ D]

theorem affine_schwartz (f : 𝓢(X,ℂ)) (g : D → X) (L : D →L[ℝ] X) (c : X)
    (hg : ∀ x, g x = L x + c) (hn : ∀ x, ‖x‖ ≤ ‖g x‖) :
    ∃ F : 𝓢(D,ℂ), ∀ x, f (g x) = F x := by
  have ht : HasTemperateGrowth g := by
    rw [funext hg]
    exact temp_add L.hasTemperateGrowth (HasTemperateGrowth.const _)
  have hu : ∃ (k : ℕ) (C : ℝ), ∀ x, ‖x‖ ≤ C * (1 + ‖g x‖)^k :=
    ⟨1,1,fun x => by rw [one_mul,pow_one]; exact (hn x).trans (le_add_of_nonneg_left zero_le_one)⟩
  exact ⟨SchwartzMap.compCLM ℝ ht hu f,fun _ => rfl⟩
end Restrict

theorem pair_schwartz (v : Test E) (t : ℝ) :
    ∃ F : 𝓢(E × E,ℂ), ∀ y, rep v (t,y) = F y :=
  affine_schwartz (rep v) (fun y => (t,y)) (ContinuousLinearMap.inr ℝ ℝ (E × E))
    (t,0) (fun y => by simp) (fun y => norm_snd_le (t,y))

theorem base_schwartz (v : Test E) (t : ℝ) (η : E) :
    ∃ F : 𝓢(E,ℂ), ∀ ξ, rep v (t,ξ,η) = F ξ := by
  obtain ⟨G,hG⟩ := pair_schwartz v t
  simp_rw [hG]
  exact affine_schwartz G (fun ξ => (ξ,η)) (ContinuousLinearMap.inl ℝ E E)
    (0,η) (fun ξ => by simp) (fun ξ => norm_fst_le (ξ,η))

omit [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem synthesis_integrable (F : 𝓢(E,ℂ)) : Integrable (synthesis F) := by
  rw [funext (synthesis_eq F)]
  exact (SchwartzMap.fourierTransformCLM ℂ F).integrable.comp_smul (by positivity)

omit [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem synthesis_cont {f : E → ℂ} (hf : Integrable f) : Continuous (synthesis f) := by
  rw [funext (synthesis_eq f)]
  exact (OnePatch.Angular.fourier_continuous hf).comp
    (by fun_prop : Continuous (fun x : E => (2 * π)⁻¹ • x))

section Euclidean
omit [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
local instance : MeasurableSpace (WithLp 2 (E × E)) := borel _
local instance : BorelSpace (WithLp 2 (E × E)) := ⟨rfl⟩

private def toHilbert (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (E × E) ≃L[ℝ] WithLp 2 (E × E) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm

private theorem hilbert_volume :
    MeasurePreserving (toHilbert E) volume volume := by
  let b := stdOrthonormalBasis ℝ E
  refine ⟨(toHilbert E).continuous.measurable,?_⟩
  rw [Measure.volume_eq_prod,← b.addHaar_eq_volume,← Basis.prod_addHaar,Basis.map_addHaar]
  have h := (b.prod b).addHaar_eq_volume
  rw [OrthonormalBasis.prod,Basis.toBasis_toOrthonormalBasis] at h
  exact h

def jointSynthesis (F : E × E → ℂ) (x q : E) : ℂ :=
  ∫ z : E × E, phase (-z.1) x * phase (-z.2) q * F z

theorem joint_schwartz (F : 𝓢(E × E,ℂ)) :
    ∃ G : 𝓢(E × E,ℂ), ∀ x q, jointSynthesis F x q = G ((2 * π)⁻¹ • (x,q)) := by
  let a := toHilbert E
  let f : 𝓢(WithLp 2 (E × E),ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ a.symm F
  let g := SchwartzMap.fourierTransformCLM ℂ f
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ a g,?_⟩
  intro x q
  change jointSynthesis F x q = 𝓕 f (a ((2 * π)⁻¹ • (x,q)))
  rw [map_smul,← synthesis_eq,synthesis,← hilbert_volume.integral_comp
    a.toHomeomorph.measurableEmbedding]
  unfold jointSynthesis
  apply integral_congr_ae
  filter_upwards with z
  change _ = phase (-(a z)) (a (x,q)) * F (a.symm (a z))
  rw [a.symm_apply_apply]
  have hp : ⟪a z,a (x,q)⟫ = ⟪z.1,x⟫ + ⟪z.2,q⟫ := WithLp.prod_inner_apply _ _
  simp only [phase,inner_neg_left,hp,Complex.ofReal_neg,Complex.ofReal_add,
    ← Complex.exp_add,← mul_add,neg_add]

theorem joint_integrable (F : 𝓢(E × E,ℂ)) (x : E) :
    Integrable (jointSynthesis F x) := by
  obtain ⟨G,h⟩ := joint_schwartz F
  let y := (2 * π)⁻¹ • x
  obtain ⟨H,hH⟩ := affine_schwartz G (fun q => (y,q)) (ContinuousLinearMap.inr ℝ E E)
    (y,0) (fun q => by simp) (fun q => norm_snd_le (y,q))
  rw [show jointSynthesis F x = fun q => H ((2 * π)⁻¹ • q) from
    funext fun q => (h x q).trans (hH _)]
  exact H.integrable.comp_smul (by positivity)

end Euclidean

end
end OnePatch.Angular.Calculus.Realization

