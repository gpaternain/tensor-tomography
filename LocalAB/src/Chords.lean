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
   {w₀ : E × Vel E → ℝ} {κ₀ : E × Vel E → G} {p q : G} {c : Atlas.Patch G H p}

/-- Charts cover the prescribed compact base region, independently
of the regularity of any phase point. No angular estimate is required. -/
structure Chord (K : Set E) (V W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (w₀ : E × Vel E → ℝ) (κ₀ : E × Vel E → G)
    {p : G} (c : Atlas.Patch G H p) (q : G) where
  a : ℝ
  b : ℝ
  w : E × V → ℝ
  P : Set (E × V → ℝ)
  ev : V → W →ₗ[ℝ] ℝ
  γ : ℝ → E × V
  η : ℝ → E × V
  ι : E × V → E × Vel E
  D : ℝ → (E × V) →L[ℝ] H
  cover : ∀ z ∈ K ×ˢ (univ : Set (Vel E)), κ₀ z = q → ∃ t ∈ Icc a b, ι (γ t) = z
  equiv : ∀ t ∈ Icc a b, ∀ᶠ z in 𝓝 (γ t), Regular P w z ↔
    Regular (Fibre.fields E E 1) w₀ (ι z)
  enters : Regular P w (γ a)
  leaves : Regular P w (γ b)
  motion : ∀ t ∈ Ioo a b, TransportAt P w γ t
  lift : ∀ t ∈ Icc a b, HasDerivAt γ (η t) t
  chord : ∀ t ∈ Icc a b, κ₀ (ι (γ t)) = q
  smooth : ∀ t ∈ Ioo a b, ∀ᶠ x in 𝓝 (γ t), ContDiffAt ℝ ∞ (c.coord ∘ κ₀ ∘ ι) x
  cont : ∀ t ∈ Ioo a b, ContinuousAt (κ₀ ∘ ι) (γ t)
  diff : ∀ t ∈ Ioo a b, HasStrictFDerivAt (c.coord ∘ κ₀ ∘ ι) (D t) (γ t)
  sub : ∀ t ∈ Ioo a b, Function.Surjective (D t)
  dim : Module.finrank ℝ H = Module.finrank ℝ V + Module.finrank ℝ V
  variational : ∀ t ∈ Ioo a b, ∀ u ∈ Ioo a b, t ≠ u → Variation (D t) (D u) (u-t)
  sep : ∀ b : W, (∀ v, ev v b = 0) → b = 0
  pol : ∀ b : W, AnalyticOnNhd ℝ (fun v => ev v b) univ
  repr : ∀ f ∈ P, ∀ x, ∃ b, ∀ v, f (x,v) = ev v b
  member : ∀ f : E → W, ContDiff ℝ ∞ f → (fun x => ev x.2 (f x.1)) ∈ P

variable {K : Set E}

def Chord.bad (r : Chord K V W w₀ κ₀ c q) :=
  {t | t ∈ Icc r.a r.b ∧ ¬Regular r.P r.w (r.γ t)}

theorem Chord.interior (r : Chord K V W w₀ κ₀ c q) {t} (h : t ∈ r.bad) :
    t ∈ Ioo r.a r.b :=
  ⟨lt_of_le_of_ne h.1.1 (fun eq => h.2 (eq ▸ r.enters)),
    lt_of_le_of_ne h.1.2 (fun eq => h.2 (eq.symm ▸ r.leaves))⟩

theorem Chord.compact (r : Chord K V W w₀ κ₀ c q) : IsCompact r.bad := by
  refine isCompact_Icc.of_isClosed_subset ?_ (fun _ h => h.1)
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro t ht
  by_cases h : t ∈ Icc r.a r.b
  · have hr : Regular r.P r.w (r.γ t) := Classical.byContradiction (fun z => ht ⟨h,z⟩)
    have hp := (r.lift t h).continuousAt.tendsto.eventually (regular_open.eventually_mem hr)
    exact hp.mono (fun _ hz hu => hu.2 hz)
  · exact (isClosed_Icc.isOpen_compl.eventually_mem h).mono (fun _ hu hz => hu hz.1)

theorem Chord.unique (r : Chord K V W w₀ κ₀ c q) : FibreUnique r.P := by
  intro a ha b hb x v h u
  obtain ⟨a',ha'⟩ := r.repr a ha x
  obtain ⟨b',hb'⟩ := r.repr b hb x
  have he : (fun z => r.ev z a') =ᶠ[𝓝 v] fun z => r.ev z b' :=
    h.mono fun _ hz => (ha' _).symm.trans (hz.trans (hb' _))
  exact (ha' u).trans ((congrFun ((r.pol a').eq_of_eventuallyEq (r.pol b') he) u).trans
    (hb' u).symm)

structure Chords (G H V W : Type) [TopologicalSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (K : Set E) (w₀ : E × Vel E → ℝ) where
  κ : E × Vel E → G
  cont : ContinuousOn κ (K ×ˢ univ)
  atlas : ∀ p : G, Atlas.Patch G H p
  charts : ∀ p, ∀ q ∈ κ '' (K ×ˢ univ), (atlas p).block ∈ 𝓝 q →
    Chord K V W w₀ κ (atlas p) q

theorem inside_support {u : E × Vel E → ℝ} (s : Sampler E 1)
    (hK : IsCompact K) (hout : ∀ x ∉ K, ∀ v, u (x,v) = 0) :
    exceptional (remainder s u) 1 ⊆ K ×ˢ univ := by
  rintro ⟨x,v⟩ hirr
  refine ⟨?_,mem_univ _⟩
  by_contra hn
  apply hirr
  refine ⟨0,?_,?_⟩
  · intro y
    exact ⟨0,fun z => rfl⟩
  · filter_upwards [continuousAt_fst.tendsto.eventually
      (hK.isClosed.isOpen_compl.eventually_mem hn)] with p hp
    change u (p.1,p.2) - traceMap E 1 (s.lift (fun i => u (p.1,i.val))) p.2 = 0
    rw [hout p.1 hp,show (fun i : s.points => u (p.1,i.val)) = 0 from funext (fun i => hout p.1 hp i.val),
      map_zero,map_zero, Pi.zero_apply, sub_zero]

end
end OnePatch.Physical.Geometry.Contour
