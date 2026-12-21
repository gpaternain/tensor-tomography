import GlobalRankTwo

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology MeasureTheory Boxes
open OnePatch.Geometry OnePatch.Elimination OnePatch.Boundary OnePatch.Projection OnePatch.Ray
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000

variable {E V W Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure (Coord Z)) [μ.IsAddHaarMeasure] (ν : Measure Z) [ν.IsAddHaarMeasure]
    (m : Measure (Site Z)) [m.IsAddHaarMeasure]


variable {G H : Type} [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [T2Space G] [PreconnectedSpace G] [NoncompactSpace G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  {s : Sampler E 1} {u : E × Vel E → ℝ}

include m in
/-- The weak, exceptional-set-only specification cannot itself be taken
as evidence for existence. In the reverse implication no charts are used. -/
theorem enlarged_iff (hn : 1 < Module.rank ℝ E) (q₀ : G) (atlas : ∀ p, Atlas.Patch G H p)
    {K : Set E} (hK : IsCompact K) (hout : ∀ x ∉ K, ∀ v, u (x,v) = 0) :
    Nonempty (Enlarged μ ν G H V W s u) ↔ remainder s u = 0 := by
  constructor
  · rintro ⟨r⟩
    exact Reduction.polynomial hn (Enlarged.extension μ ν m r)
  · intro hz
    have he : exceptional (remainder s u) 1 = ∅ := by
      rw [hz]
      apply Set.eq_empty_of_forall_not_mem
      intro x hx
      apply hx
      exact ⟨0, (by intro y; exact ⟨0,fun z => rfl⟩), Filter.EventuallyEq.rfl⟩
    refine ⟨⟨K,hK,hout,fun _ => q₀,continuousOn_const,atlas,?_⟩⟩
    intro p q hq
    rw [he,Set.image_empty] at hq
    exact False.elim hq

end
end OnePatch.Physical.Geometry.Contour
