import MPYObserved

/-! Equality of the cutoff observations from equality of their physical
values on the measured base patch. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter OnePatch.Angular.Calculus.Realization
open OnePatch.Physical.Geometry.Contour OnePatch.Packets Module
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6600

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℕ}

theorem slopeFrame_measurePreserving (b : OrthonormalBasis (Fin p) ℝ E) :
    MeasurePreserving (slopeFrame b) volume volume :=
  b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_equiv_symm _)

variable [SecondCountableTopology E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  [Measure.IsAddHaarMeasure (volume : Measure (ℝ × E))]
  {s : Set (ℝ × E)}
  {L : Lp ℂ 2 (volume : Measure (ℝ × E)) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × E))}

theorem observed_cut_congr (u v : Test E) (b : OrthonormalBasis (Fin p) ℝ E)
    (hL : ∀ w : Test E, ∀ η, L (baseSlice w η) =ᵐ[volume]
      (fun y => (jac (finrank ℝ E) : ℂ)⁻¹ * basePhysical w y η))
    (hs : MeasurableSet s) (x : Fin p → ℝ)
    (heq : ∀ y ∈ s, physical u y (slopeFrame b x) = physical v y (slopeFrame b x)) :
    observed (slopeFrame b) ((baseCut volume hs).comp L) u x =
      observed (slopeFrame b) ((baseCut volume hs).comp L) v x := by
  apply Lp.ext
  refine (observed_cut_physical_ae u b (hL u) hs x).trans
    (Filter.EventuallyEq.trans ?_ (observed_cut_physical_ae v b (hL v) hs x).symm)
  refine Eventually.of_forall fun y => ?_
  by_cases hy : y ∈ s
  · simpa only [Set.indicator_of_mem hy] using heq y hy
  · simp [hy]

end
end OnePatch.Midpoint
