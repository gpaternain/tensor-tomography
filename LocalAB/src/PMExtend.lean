import PMEnds

/-! Extend a germ near a compact set inside the open time slab.
The cutoff is one on an open neighbourhood of the compact set, so
all derivatives of the extension agree there with the given germ. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6400

theorem localized_input {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K O : Set ((ℝ × E) × E)}
    (hk : IsCompact K) (ho : IsOpen O) (h : K ⊆ O) {u : (ℝ × E) × E → ℂ}
    (hu : ContDiffOn ℝ ∞ u O)
    (ht : ∃ s : ℝ, s < 1/4 ∧ ∀ z ∈ O, |z.1.1| ≤ s) :
    ∃ v : (ℝ × E) × E → ℂ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      (∃ s : ℝ, s < 1/4 ∧ ∀ y : ℝ × E, ∀ q, s < |y.1| → v (y,q) = 0) ∧
      ∀ z ∈ K, v =ᶠ[𝓝 z] u := by
  haveI := FiniteDimensional.proper ℝ E
  obtain ⟨V,hV,hKV,hVO,_⟩ := exists_open_between_and_isCompact_closure hk ho h
  obtain ⟨W,hW,hKW,hWV,hw⟩ := exists_open_between_and_isCompact_closure hk hV hKV
  obtain ⟨b,db,hb,_,hone,hs⟩ := smooth_cut_between hw hV hWV
  let v := fun z => b z • u z
  have hv : support v ⊆ support b := by
    intro z hz hzero
    exact hz (show b z • u z = 0 by rw [hzero,zero_smul])
  refine ⟨v,contDiff_iff_contDiffAt.mpr ?_,hb.mono hv,?_,?_⟩
  · intro z
    by_cases hz : z ∈ O
    · exact db.contDiffAt.smul (hu.contDiffAt (ho.mem_nhds hz))
    have hz' : z ∉ tsupport v := fun he => hz (hVO (closure_mono (hv.trans hs) he))
    exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      (not_mem_tsupport_iff_eventuallyEq.mp hz')
  · obtain ⟨s,hs',ht'⟩ := ht
    refine ⟨s,hs',fun y q hy => ?_⟩
    by_contra hn
    exact (not_le_of_gt hy) (ht' _ (hVO (subset_closure (hs (hv hn)))))
  · intro z hz
    filter_upwards [hW.mem_nhds (hKW hz)] with x hx
    unfold v
    rw [hone x (subset_closure hx),one_smul]

end
end OnePatch.Angular.Calculus.Realization
