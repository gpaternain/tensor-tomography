import PMBase
import PMFourDerivative
import RCoordinate

/-! The frequency derivative really acts by multiplication by slope. -/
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


theorem hilbert_coord (w : Setting Ψ) (i : E) (v : Test E) (t : ℝ)
    {f : 𝓢(WithLp 2 (E × E),ℂ)} (hf : ∀ z, hilbertRep (rep v) (t,z) = f z)
    (z : WithLp 2 (E × E)) :
    hilbertRep (rep (action w (coordinate i) v)) (t,z) =
      -Complex.I * fderiv ℝ f z (slabPair E (0,i)) := by
  let a := slabPair E
  let L := (ContinuousLinearMap.inr ℝ ℝ (E × E)).comp a.symm.toContinuousLinearMap
  let g := fun y => (t,0,0) + L y
  have he : (⇑f) = (⇑(rep v)) ∘ g := by
    funext y
    rw [← hf,hilbertRep_apply]
    simp [g,L,a]
  have hd : HasFDerivAt g L z := (L.hasFDerivAt.const_add (t,0,0))
  have hl : L (a (0,i)) = ed i := by simp [L,ed]
  have hg : g z = (t,a.symm z) := by simp [g,L]
  rw [he,((rep v).differentiableAt.hasFDerivAt.comp z hd).fderiv,
    ContinuousLinearMap.comp_apply,hl,hg,hilbertRep_apply]
  change rep (-rotate (applyOp (diffOp (ed i)) v)) (t,a.symm z) = _
  rw [map_neg,neg_mul]
  exact congrArg Neg.neg ((rep_rotate _ _).trans (by rw [rep_diffOp]))

theorem physical_coordinate (w : Setting Ψ) (i : E) (v : Test E) (y : ℝ × E) (q : E) :
    physical (action w (coordinate i) v) y q = (⟪i,q⟫ : ℂ) * physical v y q := by
  obtain ⟨t,x⟩ := y
  obtain ⟨f,hf⟩ := hilbertSlice v t
  have he : ⟪slabPair E (0,i),slabPair E (x,q)⟫ = ⟪(0:E),x⟫ + ⟪i,q⟫ :=
    WithLp.prod_inner_apply _ _
  simp only [physical_raw,rawPhysical,hilbert_coord w i v t hf,hf,synthesis_coordinate,
    he,inner_zero_left,zero_add]
  exact mul_left_comm _ _ _

end
end OnePatch.Angular.Calculus.Realization
