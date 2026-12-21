import PMJoint
import PMFourInverse
import PMUnits

/-! Partial synthesis on the entire time slab in the original coordinates. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6200

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local instance : MeasurableSpace (WithLp 2 (E × E)) := borel _
local instance : BorelSpace (WithLp 2 (E × E)) := ⟨rfl⟩


def SlabZero (F : 𝓢(Phase E,ℂ)) : Prop := ∀ t : ℝ, 1/4 ≤ |t| → ∀ z, F (t,z) = 0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem SlabZero.hilbert {F : 𝓢(Phase E,ℂ)} (hf : SlabZero F) :
    ∀ t : ℝ, 1/4 ≤ |t| → ∀ z, hilbertRep F (t,z) = 0 :=
  fun t ht z => hf t ht ((slabPair E).symm z)

omit [MeasurableSpace E] [BorelSpace E] in
theorem raw_schwartz (F : 𝓢(Phase E,ℂ)) (hf : SlabZero F) :
    ∃ G : 𝓢(Phase E,ℂ), SlabZero G ∧ ∀ t z, G (t,z) = rawPhysical F t z := by
  obtain ⟨H,hH⟩ := partial_synthesis (hilbertRep F) hf.hilbert
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (slabToHilbert E) H,?_,?_⟩
  · intro t ht z
    change H (t,slabPair E z) = 0
    simp only [← hH,hf.hilbert t ht,synthesis,mul_zero,integral_zero]
  · intro t z
    exact (hH t (slabPair E z)).symm

omit [MeasurableSpace E] [BorelSpace E] in
theorem raw_preimage (G : 𝓢(Phase E,ℂ)) (hg : SlabZero G) :
    ∃ F : 𝓢(Phase E,ℂ), SlabZero F ∧ ∀ t z, rawPhysical F t z = G (t,z) := by
  obtain ⟨H,hH,e⟩ := partial_inverse (hilbertRep G) hg.hilbert
  let F := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (slabToHilbert E) H
  refine ⟨F,fun t ht z => hH t ht (slabPair E z),?_⟩
  have eq : hilbertRep F = H := by
    apply SchwartzMap.ext
    intro z
    change H (slabToHilbert E ((slabToHilbert E).symm z)) = H z
    rw [ContinuousLinearEquiv.apply_symm_apply]
  intro t z
  rw [rawPhysical,eq,e,hilbertRep_apply,ContinuousLinearEquiv.symm_apply_apply]

variable [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

theorem physical_joint_schwartz (v : Test E) : ∃ H : 𝓢(Phase E,ℂ), SlabZero H ∧
    ∀ t x q, physical v (t,x) q = H (t,x,q) := by
  obtain ⟨G,hg,e⟩ := raw_schwartz (rep v) (fun t ht z => rep_zero v (t,z) ht)
  refine ⟨physicalFactor E • G,?_,?_⟩
  · intro t ht z
    rw [SchwartzMap.smul_apply,hg t ht,smul_zero]
  · intro t x q
    rw [physical_raw,SchwartzMap.smul_apply,e,smul_eq_mul]

end
end OnePatch.Angular.Calculus.Realization
