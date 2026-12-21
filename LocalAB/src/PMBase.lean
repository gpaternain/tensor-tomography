import PMRealize
import MDPhase

/-! Spatial differentiation of the physical realization. -/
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
variable [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] {Ψ : ℝ → Type*}


theorem hilbertSlice (u : Test E) (t : ℝ) :
    ∃ f : 𝓢(WithLp 2 (E × E),ℂ), ∀ z, hilbertRep (rep u) (t,z) = f z :=
  affine_schwartz (hilbertRep (rep u)) (fun z => (t,z))
    (ContinuousLinearMap.inr ℝ ℝ (WithLp 2 (E × E))) (t,0)
    (fun z => by simp) (fun z => norm_snd_le (t,z))

theorem hilbertSlice_int (u : Test E) (t : ℝ) :
    Integrable (fun z => hilbertRep (rep u) (t,z)) := by
  obtain ⟨F,hF⟩ := hilbertSlice u t
  simp_rw [hF]
  exact F.integrable

theorem physical_base (w : Setting Ψ) (i : Index E) (v : Test E) (t : ℝ) (x q : E) :
    HasDerivAt (fun h : ℝ => physical v (t,x+h • stdOrthonormalBasis ℝ E i) q)
      (-physical (action w (dirs xiProj i) v) (t,x) q) 0 := by
  let a := slabPair E
  let b := stdOrthonormalBasis ℝ E i
  let u := action w (dirs xiProj i) v
  have hi (k : WithLp 2 (E × E)) : hilbertRep (rep u) (t,k) =
      ((⟪a (b,0),k⟫ : ℂ) * Complex.I) * hilbertRep (rep v) (t,k) := by
    obtain ⟨z,rfl⟩ := a.surjective k
    have e : ⟪a (b,0),a z⟫ = ⟪b,z.1⟫ + ⟪(0:E),z.2⟫ := WithLp.prod_inner_apply _ _
    rw [hilbertRep_apply,hilbertRep_apply,show (slabPair E).symm (a z) = z from
      a.symm_apply_apply z,e,inner_zero_left,add_zero]
    unfold u dirs
    rw [freqDir_apply,Complex.real_smul,← mul_assoc]
    rfl
  have h := (synth_direction (hilbertSlice_int v t) (hilbertSlice_int u t)
    (a (x,q)) (a (b,0)) hi).const_mul (physicalFactor E)
  have eq (r : ℝ) : a (x,q) + r • a (b,0) = a (x+r • b,q) := by
    rw [← map_smul,← map_add]
    simp
  simp only [eq,mul_neg] at h
  simp only [physical_raw]
  exact h

end
end OnePatch.Angular.Calculus.Realization
