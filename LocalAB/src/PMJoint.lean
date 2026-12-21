import MPHLinear

/-! The physical map is the normalized partial transform on the Hilbert sum. -/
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

def slabPair (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (E × E) ≃L[ℝ] WithLp 2 (E × E) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm

theorem slabPair_volume :
    MeasurePreserving (slabPair E) volume volume := by
  let b := stdOrthonormalBasis ℝ E
  refine ⟨(slabPair E).continuous.measurable,?_⟩
  rw [Measure.volume_eq_prod,← b.addHaar_eq_volume,← Basis.prod_addHaar,Basis.map_addHaar]
  have h := (b.prod b).addHaar_eq_volume
  rw [OrthonormalBasis.prod,Basis.toBasis_toOrthonormalBasis] at h
  exact h

def slabToHilbert (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Phase E ≃L[ℝ] ℝ × WithLp 2 (E × E) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prod (slabPair E)

def hilbertRep (F : 𝓢(Phase E,ℂ)) : 𝓢(ℝ × WithLp 2 (E × E),ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (slabToHilbert E).symm F

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hilbertRep_apply (F : 𝓢(Phase E,ℂ)) (t : ℝ) (k : WithLp 2 (E × E)) :
    hilbertRep F (t,k) = F (t,(slabPair E).symm k) := rfl

def rawPhysical (F : 𝓢(Phase E,ℂ)) (t : ℝ) (x : E × E) : ℂ :=
  synthesis (fun k => hilbertRep F (t,k)) (slabPair E x)

theorem raw_joint (F : 𝓢(Phase E,ℂ)) (t : ℝ) (x q : E) :
    rawPhysical F t (x,q) = jointSynthesis (fun z => F (t,z)) x q := by
  let a := slabPair E
  rw [rawPhysical,synthesis,jointSynthesis,← slabPair_volume.integral_comp
    a.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with z
  change phase (-(a z)) (a (x,q)) * F (t,a.symm (a z)) = _
  rw [a.symm_apply_apply]
  have hp : ⟪a z,a (x,q)⟫ = ⟪z.1,x⟫ + ⟪z.2,q⟫ := WithLp.prod_inner_apply _ _
  simp only [phase,inner_neg_left,hp,Complex.ofReal_neg,Complex.ofReal_add,
    ← Complex.exp_add,← mul_add,neg_add]

variable [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

def physicalFactor (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℂ :=
  (jac (finrank ℝ E) : ℂ)⁻¹ * (√(jac (finrank ℝ E)) : ℂ)⁻¹

theorem physical_raw (v : Test E) (t : ℝ) (x q : E) :
    physical v (t,x) q = physicalFactor E * rawPhysical (rep v) t (x,q) := by
  rw [raw_joint]
  obtain ⟨G,hG⟩ := pair_schwartz v t
  have e : basePhysical v (t,x) = fun η => (√(jac (finrank ℝ E)) : ℂ)⁻¹ *
        synthesis (fun ξ => G (ξ,η)) x := by
    funext η
    simp only [basePhysical,hG]
  simp only [physical,e,physicalFactor,hG,synthesis_const,mul_assoc]
  rw [joint_eq]

end
end OnePatch.Angular.Calculus.Realization
