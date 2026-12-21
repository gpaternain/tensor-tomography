import Global

/-!
An exterior ball on a general chord space, and global elimination of
the irregular set from two analytic inputs. Charts are local even when
the space of oriented chords has no single global coordinate system.
-/

namespace OnePatch.Atlas
open Filter Set Topology Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section

variable {G H : Type*} [TopologicalSpace G] [T2Space G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A closed coordinate neighborhood. Only continuity on the closed
neighborhood is used. Its boundary is kept away from the centre. -/
structure Patch (G H : Type*) [TopologicalSpace G] [NormedAddCommGroup H] (p : G) where
  coord : G → H
  block : Set G
  closed : IsClosed block
  inside : block ∈ 𝓝 p
  cont : ContinuousOn coord block
  inj : InjOn coord block

omit [T2Space G] [InnerProductSpace ℝ H] in
/-- Compactness inside a chart separates its centre from the part of
a compact set on the chart's edge. -/
theorem separated {A : Set G} {p : G} (c : Patch G H p) (hA : IsCompact A) :
    ∃ ε > (0:ℝ), ∀ q ∈ A ∩ c.block, dist (c.coord q) (c.coord p) < ε →
      c.block ∈ 𝓝 q := by
  let edge := (A ∩ c.block) ∩ (interior c.block)ᶜ
  have hk : IsCompact edge := (hA.inter_right c.closed).inter_right isOpen_interior.isClosed_compl
  by_cases hn : edge.Nonempty
  · have hf : ContinuousOn (fun x => dist (c.coord x) (c.coord p)) edge :=
      (continuous_id.dist (continuous_const (y := c.coord p))).comp_continuousOn
        (c.cont.mono (show edge ⊆ c.block from fun _ h => h.1.2))
    obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn hn hf
    have hp := mem_interior_iff_mem_nhds.mpr c.inside
    have hxp : c.coord x ≠ c.coord p := fun he =>
      hx.2 ((c.inj hx.1.2 (mem_of_mem_nhds c.inside) he).symm ▸ hp)
    refine ⟨_,dist_pos.mpr hxp,fun q hq h => ?_⟩
    apply Classical.byContradiction
    intro hh
    exact (not_lt_of_ge (hmin (show q ∈ edge from
      ⟨hq,fun hi => hh (mem_interior_iff_mem_nhds.mp hi)⟩))) h
  · refine ⟨1,one_pos,fun q hq _ => ?_⟩
    apply Classical.byContradiction
    intro hh
    exact hn ⟨q,hq,fun hi => hh (mem_interior_iff_mem_nhds.mp hi)⟩

/-- The supporting ball may touch the compact image at a different
point from the boundary point used to select the chart. -/
theorem support [PreconnectedSpace G] [NoncompactSpace G]
    {A : Set G} (hA : IsCompact A) (ha : A.Nonempty) (atlas : ∀ p : G, Patch G H p) :
    ∃ p : G, ∃ q ∈ A, ∃ β : H → ℝ, ∃ ℓ : H →L[ℝ] ℝ,
      (atlas p).block ∈ 𝓝 q ∧ β ((atlas p).coord q) = 0 ∧
      (∀ b ∈ A ∩ (atlas p).block, β ((atlas p).coord b) ≤ 0) ∧
      ℓ ≠ 0 ∧ HasStrictFDerivAt β ℓ ((atlas p).coord q) ∧ ContDiff ℝ ∞ β := by
  obtain ⟨p,hp⟩ := nonempty_frontier_iff.mpr ⟨ha,hA.ne_univ⟩
  have hpa := hA.isClosed.frontier_subset hp
  rw [frontier_eq_closure_inter_closure] at hp
  let c := atlas p
  have hpb := mem_of_mem_nhds c.inside
  obtain ⟨ε,he,hsep⟩ := separated c hA
  have hnear := (c.cont.continuousAt c.inside).tendsto.eventually
    (Metric.ball_mem_nhds (c.coord p) (half_pos he))
  obtain ⟨z,hz,hzb,hzd⟩ := ((mem_closure_iff_frequently.mp hp.2).and_eventually
    ((show ∀ᶠ x in 𝓝 p, x ∈ c.block from c.inside).and hnear)).exists
  have hzlt : dist (c.coord z) (c.coord p) < ε / 2 := hzd
  have hk := (hA.inter_right c.closed).image_of_continuousOn
    (c.cont.mono (inter_subset_right : A ∩ c.block ⊆ c.block))
  obtain ⟨_,⟨q,hq,rfl⟩,hmin⟩ := hk.exists_isMinOn
    ⟨_,mem_image_of_mem c.coord (show p ∈ A ∩ c.block from ⟨hpa,hpb⟩)⟩
    (continuous_id.dist (continuous_const (y := c.coord z))).continuousOn
  have hqz : c.coord q ≠ c.coord z :=
    fun h => hz ((c.inj hq.2 hzb h) ▸ hq.1)
  have hqdist : dist (c.coord q) (c.coord z) ≤ dist (c.coord p) (c.coord z) :=
    hmin (mem_image_of_mem c.coord ⟨hpa,hpb⟩)
  have hi := hsep q hq ((dist_triangle (c.coord q) (c.coord z) (c.coord p)).trans_lt
    (by rw [dist_comm (c.coord p)] at hqdist; linarith))
  let v := c.coord q - c.coord z
  let β (x : H) := ⟪v,v⟫ - ⟪x - c.coord z,x - c.coord z⟫
  have hh : HasStrictFDerivAt (fun x : H => x - c.coord z) (ContinuousLinearMap.id ℝ H)
      (c.coord q) := (hasStrictFDerivAt_id _).sub_const _
  have hd := (((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := H)).hasStrictFDerivAt
    (v,v)).comp (c.coord q) (hh.prodMk hh)).const_sub ⟪v,v⟫
  refine ⟨p,q,hq.1,β,_,hi,sub_self _,?_,?_,hd,?_⟩
  · intro b hb
    have hle : dist (c.coord q) (c.coord z) ≤ dist (c.coord b) (c.coord z) :=
      hmin (mem_image_of_mem c.coord hb)
    simp only [dist_eq_norm] at hle
    exact sub_nonpos.mpr (by
      rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2)
  · intro h
    have hh' := DFunLike.congr_fun h v
    change -(⟪v,v⟫ + ⟪v,v⟫) = 0 at hh'
    have hpos : 0 < ⟪v,v⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr hqz)
    linarith
  · have hc : ContDiff ℝ ∞ (fun x : H => x - c.coord z) := contDiff_id.sub contDiff_const
    exact contDiff_const.sub ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := H)).contDiff.comp
      (hc.prodMk hc))

end
end OnePatch.Atlas

