import MPXPartial
import MPHSchwartz
import MSBase

/-! The bounded observation used to reconstruct the normalized physical field. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter OnePatch.Angular.Calculus.Realization OnePatch.Packets Module
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 170000

theorem exists_physical_observation (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
    [Measure.IsAddHaarMeasure (volume : Measure (ℝ × E))] :
    ∃ L : Lp ℂ 2 (volume : Measure (ℝ × E)) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × E)),
      ∀ (v : Test E) (η : E), L (baseSlice v η) =ᵐ[volume]
        (fun y => (jac (finrank ℝ E) : ℂ)⁻¹ * basePhysical v y η) := by
  obtain ⟨P,hP⟩ := exists_partial_synthesis E
  let a : ℂ := (jac (finrank ℝ E) : ℂ)⁻¹ * (Real.sqrt (jac (finrank ℝ E)) : ℂ)⁻¹
  refine ⟨a • P,fun v η => ?_⟩
  let F := fun y : ℝ × E => rep v (y.1,y.2,η)
  have hc : Continuous F :=
    (rep v).continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hi : ∀ t, Integrable (fun ξ => F (t,ξ)) := fun t => rep_slice_int v t η
  have hs : ∀ t, Integrable (synthesis (fun ξ => F (t,ξ))) := by
    intro t
    obtain ⟨G,hG⟩ := base_schwartz v t η
    simp only [F,hG]
    exact synthesis_integrable G
  have ht := hP (baseSlice v η) F hc hi hs (baseSlice_ae v η)
  rw [ContinuousLinearMap.smul_apply]
  filter_upwards [ht,Lp.coeFn_smul a (P (baseSlice v η))] with y hy ha
  rw [ha,Pi.smul_apply,hy,smul_eq_mul]
  simp only [F,a,basePhysical,mul_assoc]

end
end OnePatch.Midpoint
