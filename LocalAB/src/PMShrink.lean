import PMEnds

/-! Separate the origin in the transverse space from the compact image
of a nonzero displacement field. Both assertions hold on open sets. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6400

theorem transverse_bump {X : Type*} [TopologicalSpace X] {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L : X → E × E} {K : Set X} (hk : IsCompact K) (hc : ContinuousOn L K)
    (hn : ∀ z ∈ K, L z ≠ 0) :
    ∃ β : E × E → ℝ, ContDiff ℝ ∞ β ∧ (∀ x, β x ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ᶠ x in 𝓝 0, β x = 1) ∧ (∀ z ∈ K, ∀ᶠ x in 𝓝 (L z), β x = 0) := by
  haveI := FiniteDimensional.proper ℝ E
  have hO : IsOpen (L '' K)ᶜ := (hk.image_of_continuousOn hc).isClosed.isOpen_compl
  have h : ({0} : Set (E × E)) ⊆ (L '' K)ᶜ := by
    rintro x hx ⟨z,hz,he⟩
    exact hn z hz (he.trans (Set.mem_singleton_iff.mp hx))
  obtain ⟨V,hV,h0,hV',_⟩ := exists_open_between_and_isCompact_closure isCompact_singleton hO h
  obtain ⟨W,hW,hW0,hWV,hkW⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton hV h0
  obtain ⟨β,hβ,_,hr,hone,hs⟩ := smooth_cut_between hkW hV hWV
  refine ⟨β,hβ,hr,?_,fun z hz => ?_⟩
  · filter_upwards [hW.mem_nhds (hW0 (Set.mem_singleton _))] with x hx
    exact hone x (subset_closure hx)
  · have he : L z ∈ (closure V)ᶜ := fun hx => hV' hx (Set.mem_image_of_mem L hz)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds he] with x hx
    by_contra hne
    exact hx (subset_closure (hs hne))

end
end OnePatch.Angular.Calculus.Realization
