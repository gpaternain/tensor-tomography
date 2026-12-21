import Chords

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
   {w₀ : E × Vel E → ℝ} {κ₀ : E × Vel E → G} {p q : G} {c : Atlas.Patch G H p}

variable {K : Set E}

/-- What remains at a single marked point before any analysis in velocity. -/
def Isolated (P : Set (E × V → ℝ)) (w : E × V → ℝ) (γ η : ℝ → E × V) (t : ℝ) : Prop :=
  ¬ Regular P w (γ t) ∧
  (∀ᶠ u in 𝓝 t, u ≠ t → Regular P w (γ u)) ∧
  ∃ s : E → ℝ, (∀ᶠ x in 𝓝 (γ t).1, ContDiffAt ℝ ∞ s x) ∧ s (γ t).1 = 0 ∧
    fderiv ℝ s (γ t).1 ≠ 0 ∧ fderiv ℝ s (γ t).1 (η t).1 = 0 ∧
    (∀ᶠ x in 𝓝 (γ t).1, s x < 0 → Regular P w (x,(γ t).2))

variable [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]

theorem Chord.isolate (r : Chord K V W w₀ κ₀ c q)
    (hk : exceptional w₀ 1 ⊆ K ×ˢ univ) (hit : q ∈ κ₀ '' exceptional w₀ 1)
    (hq : c.block ∈ 𝓝 q)
    {β : H → ℝ} {ℓ : H →L[ℝ] ℝ} (hz : β (c.coord q) = 0)
    (hside : ∀ b ∈ (κ₀ '' exceptional w₀ 1) ∩ c.block, β (c.coord b) ≤ 0)
    (hn : ℓ ≠ 0) (hd : HasStrictFDerivAt β ℓ (c.coord q))
    (hs : ContDiff ℝ ∞ β) :
    ∃ t ∈ Ioo r.a r.b, r.bad = {t} ∧ Isolated r.P r.w r.γ r.η t := by
  have ne : r.bad.Nonempty := by
    obtain ⟨z,hz',he⟩ := hit
    obtain ⟨t,ht,ht'⟩ := r.cover z (hk hz') he
    refine ⟨t,ht,fun h => hz' ?_⟩
    rw [← ht']
    exact (r.equiv t ht).self_of_nhds.mp h
  let φ := β ∘ c.coord ∘ κ₀ ∘ r.ι
  have data : ContactData r.P r.w r.γ φ r.bad r.D ℓ := by
    refine ⟨r.unique,r.compact,?_,fun t ht => r.motion t (r.interior ht),
      fun t ht => (r.lift t ht.1).continuousAt,?_,?_,?_,hn,r.dim,?_⟩
    · intro t ht
      filter_upwards [isOpen_Ioo.eventually_mem (r.interior ht)] with u hu
      exact ⟨fun h => h.2,fun h => ⟨Ioo_subset_Icc_self hu,h⟩⟩
    · intro t ht
      filter_upwards [isOpen_Ioo.eventually_mem (r.interior ht)] with u hu
      exact (congrArg (β ∘ c.coord) (r.chord u (Ioo_subset_Icc_self hu))).trans hz
    · intro t ht
      have hp : ∀ᶠ x in 𝓝 (r.γ t), κ₀ (r.ι x) ∈ c.block :=
        (r.cont t (r.interior ht)).tendsto.eventually
          (by rw [Function.comp_apply,r.chord t ht.1]; exact hq)
      filter_upwards [hp,r.equiv t ht.1] with x hx hx'
      intro h
      by_contra hu
      exact not_lt_of_ge (hside _ ⟨⟨r.ι x,fun h => hu (hx'.mpr h),rfl⟩,hx⟩) h
    · intro t ht
      have hd' : HasStrictFDerivAt β ℓ ((c.coord ∘ κ₀ ∘ r.ι) (r.γ t)) := by
        rw [Function.comp_apply,Function.comp_apply,r.chord t ht.1]; exact hd
      exact hd'.comp _ (r.diff t (r.interior ht))
    · intro t ht u hu hne
      let d := r.variational t (r.interior ht) u (r.interior hu) hne
      exact Global.exponential_test d.L d.X d.J d.a d.n (sub_ne_zero.mpr hne.symm)
        d.invariant d.kernel d.variation d.radial d.unit d.normal d.coords d.simple
  obtain ⟨t,ht,hbad,hrest⟩ := data.marked ne
    (fun t ht => (r.smooth t (r.interior ht)).mono fun _ hx => hs.contDiffAt.comp _ hx)
    (fun t ht => r.sub t (r.interior ht)) r.η (fun t ht => r.lift t ht.1)
  exact ⟨t,r.interior ht,hbad,hrest⟩

end
end OnePatch.Physical.Geometry.Contour
