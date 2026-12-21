import MPHSchwartz

/-! Full Fourier synthesis in a product of two different Euclidean spaces.
The product volume is transported to the Hilbert sum before applying the
Schwartz-space Fourier transform. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 7000

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]


variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

local instance : MeasurableSpace (WithLp 2 (X × Y)) := borel _
local instance : BorelSpace (WithLp 2 (X × Y)) := ⟨rfl⟩

private def pairEquiv (X Y : Type*) [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] :
    (X × Y) ≃L[ℝ] WithLp 2 (X × Y) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm

private theorem pair_volume :
    MeasurePreserving (pairEquiv X Y) volume volume := by
  let b := stdOrthonormalBasis ℝ X
  let c := stdOrthonormalBasis ℝ Y
  refine ⟨(pairEquiv X Y).continuous.measurable,?_⟩
  rw [Measure.volume_eq_prod,← b.addHaar_eq_volume,← c.addHaar_eq_volume,
    ← Basis.prod_addHaar,Basis.map_addHaar]
  have h := (b.prod c).addHaar_eq_volume
  rw [OrthonormalBasis.prod,Basis.toBasis_toOrthonormalBasis] at h
  exact h

private def scaleEquiv (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] :
    D ≃L[ℝ] D := ContinuousLinearEquiv.equivOfInverse
      ((2 * π)⁻¹ • ContinuousLinearMap.id ℝ D)
      ((2 * π) • ContinuousLinearMap.id ℝ D)
      (fun x => smul_inv_smul₀ (show (2 * π : ℝ) ≠ 0 by positivity) x)
      (fun x => inv_smul_smul₀ (show (2 * π : ℝ) ≠ 0 by positivity) x)

theorem pair_synthesis (F : 𝓢(X × Y,ℂ)) :
    ∃ G : 𝓢(X × Y,ℂ), ∀ x y, (∫ z : X × Y, phase (-z.1) x * phase (-z.2) y * F z) =
      G (x,y) := by
  let a := pairEquiv X Y
  let f : 𝓢(WithLp 2 (X × Y),ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ a.symm F
  let g := SchwartzMap.fourierTransformCLM ℂ f
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ ((scaleEquiv (X × Y)).trans a) g,?_⟩
  intro x y
  change _ = 𝓕 f (a ((2 * π)⁻¹ • (x,y)))
  rw [map_smul,← synthesis_eq,synthesis,← pair_volume.integral_comp
    a.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with z
  change _ = phase (-(a z)) (a (x,y)) * F (a.symm (a z))
  rw [a.symm_apply_apply]
  have hp : ⟪a z,a (x,y)⟫ = ⟪z.1,x⟫ + ⟪z.2,y⟫ := WithLp.prod_inner_apply _ _
  simp only [phase,inner_neg_left,hp,Complex.ofReal_neg,Complex.ofReal_add,
    ← Complex.exp_add,← mul_add,neg_add]

end
end OnePatch.Angular.Calculus.Realization
