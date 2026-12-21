import PMJoint
import PMFourZero

/-! Inversion is pointwise in time. A scalar relation on any one time slice
is preserved exactly after transforming that slice. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6200

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

local instance : MeasurableSpace (WithLp 2 (E × E)) := borel _
local instance : BorelSpace (WithLp 2 (E × E)) := ⟨rfl⟩


theorem raw_coefficient (F : 𝓢(Phase E,ℂ)) (t : ℝ) (z : E × E) :
    analysis (fun x => rawPhysical F t ((slabPair E).symm x)) (slabPair E z) =
      (jac (finrank ℝ (WithLp 2 (E × E))) : ℂ) * F (t,z) := by
  obtain ⟨f,hf⟩ := affine_schwartz (hilbertRep F) (fun x => (t,x))
    (ContinuousLinearMap.inr ℝ ℝ (WithLp 2 (E × E))) (t,0)
    (fun x => by simp) (fun x => norm_snd_le (t,x))
  have h := analysis_inversion f.continuous f.integrable (synthesis_integrable f) (slabPair E z)
  have eq : f (slabPair E z) = F (t,z) := by
    rw [← hf,hilbertRep_apply,ContinuousLinearEquiv.symm_apply_apply]
  rw [eq] at h
  simp only [rawPhysical,ContinuousLinearEquiv.apply_symm_apply,hf]
  exact h

theorem raw_scalar_slice {F G : 𝓢(Phase E,ℂ)} {t : ℝ} {c : ℂ}
    (h : ∀ z, rawPhysical F t z = c * rawPhysical G t z) (z : E × E) :
    F (t,z) = c * G (t,z) := by
  have e := raw_coefficient F t z
  simp_rw [h] at e
  rw [analysis_const,raw_coefficient,mul_left_comm] at e
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (jac_pos _).ne') e.symm

theorem raw_zero_slice {F : 𝓢(Phase E,ℂ)} {t : ℝ}
    (h : ∀ z, rawPhysical F t z = 0) (z : E × E) : F (t,z) = 0 := by
  have h' : ∀ x, synthesis (fun k => hilbertRep F (t,k)) x = 0 := by
    intro x
    simpa only [rawPhysical,ContinuousLinearEquiv.apply_symm_apply] using h ((slabPair E).symm x)
  simpa only [hilbertRep_apply,ContinuousLinearEquiv.symm_apply_apply] using
    synth_eq_zero (hilbertRep F) t h' (slabPair E z)

end
end OnePatch.Angular.Calculus.Realization
