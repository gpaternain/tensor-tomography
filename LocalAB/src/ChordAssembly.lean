import ChordMotion

/-! Construct the contact chart from incoming coordinates, exponential
shooting and the quadratic transport law. The input contains no
differentiated formulas for the chord projection. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology OnePatch.Boundary OnePatch.Geometry OnePatch.RankTwo
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 120000


variable {E V G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {κ : E × V → H} {γ : ℝ → E × V} {t : ℝ}
    {c : VelocityChart E V} {w : E × V → ℝ}

/-- The derivative is with respect to elapsed time only. -/
structure FlowAt (T : FrameTransport c w) (κ : E × V → H) (γ : ℝ → E × V) (t : ℝ)
    extends TimeChart κ (γ t) where
  ode : ∀ᶠ y in 𝓝 (time (γ t),κ (γ t)),
    HasDerivAt (fun r => lift (r,y.2)) (T.X (lift y)) y.1
  cont : ∀ᶠ y in 𝓝 (time (γ t),κ (γ t)), ContinuousAt lift y
  elapsed : ∀ᶠ r in 𝓝 t, time (γ r) = time (γ t) + (r-t)

variable {T : FrameTransport c w}

def FlowAt.motion (C : FlowAt T κ γ t) (hc : ContinuousAt γ t)
    (hk : ∀ᶠ r in 𝓝 t, κ (γ r) = κ (γ t)) :
    TransportAt c.fields w γ t := by
  classical
  let m := fun z : ℝ × E × V => (C.time z.2 + (z.1-t),κ z.2)
  let φ := C.lift ∘ m
  let ψ := fun s : ℝ => if s = t then id else fun x => φ (s,x)
  have hm : m (t,γ t) = (C.time (γ t),κ (γ t)) := by simp [m]
  have ht : ContinuousAt m (t,γ t) :=
    ((C.clock.continuousAt.comp (f := @Prod.snd ℝ (E × V)) (x := (t,γ t))
      continuousAt_snd).add (continuousAt_fst.sub continuousAt_const)).prodMk
      (C.coord.continuousAt.comp (f := @Prod.snd ℝ (E × V)) (x := (t,γ t)) continuousAt_snd)
  have ht' := ht.tendsto
  rw [hm] at ht'
  have he (s : ℝ) (x : E × V) (hx : C.lift (C.time x,κ x) = x) : ψ s x = φ (s,x) := by
    by_cases h : s = t
    · subst s; simp [ψ,φ,m,hx]
    · simp [ψ,h]
  refine T.motion ψ (by simp [ψ]) ?_ ?_ ?_ ?_
  · filter_upwards [C.elapsed,hk,hc.tendsto.eventually C.left] with s hs hs' h
    rw [he s _ C.toTimeChart.base]
    change C.lift (C.time (γ t) + (s-t),κ (γ t)) = γ s
    rw [← hs,← hs']
    exact h
  · have hφ : ContinuousAt φ (t,γ t) :=
      ContinuousAt.comp (f := m) (g := C.lift) (x := (t,γ t))
        (by rw [hm]; exact C.smooth.continuousAt) ht
    exact hφ.congr_of_eventuallyEq (continuousAt_snd.tendsto.eventually C.left |>.mono fun z hz => he z.1 z.2 hz)
  · have h : Tendsto (fun s => (s,γ t)) (𝓝 t) (𝓝 (t,γ t)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [h.eventually (ht'.eventually C.cont)] with s hs
    have hφ : ContinuousAt (fun x => φ (s,x)) (γ t) :=
      hs.comp (f := fun x => (C.time x + (s-t),κ x))
        ((C.clock.continuousAt.add continuousAt_const).prodMk C.coord.continuousAt)
    exact hφ.congr_of_eventuallyEq (C.left.mono fun x hx => he s x hx)
  · filter_upwards [ht'.eventually C.ode,continuousAt_snd.tendsto.eventually C.left]
      with z hz hx
    have hd : HasDerivAt (fun s => C.time z.2 + (s-t)) 1 z.1 :=
      ((hasDerivAt_id' _).sub_const _).const_add _
    have h := hz.scomp z.1 hd
    rw [one_smul] at h
    rw [he z.1 z.2 hx]
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => he s _ hx)

variable {w₀ : E × Vel E → ℝ} {κ₀ : E × Vel E → G} {p q : G}
    {a : Atlas.Patch G H p} {K : Set E}

/-- A common velocity chart along a compact chord segment, with
interior time charts and a local logarithm for each distinct pair. -/
structure GeodesicSegment (K : Set E) (c : VelocityChart E V) (w₀ : E × Vel E → ℝ)
    (κ₀ : E × Vel E → G) {p : G} (a : Atlas.Patch G H p) (q : G) where
  start : ℝ
  stop : ℝ
  path : ℝ → E × V
  transport : FrameTransport c (w₀ ∘ c.lift)
  cover : ∀ z ∈ K ×ˢ (univ : Set (Vel E)), κ₀ z = q →
    ∃ t ∈ Icc start stop, c.lift (path t) = z
  enters : (path start).1 ∉ K
  leaves : (path stop).1 ∉ K
  velocity : ∀ t ∈ Icc start stop, HasDerivAt path (transport.X (path t)) t
  chord : ∀ t ∈ Icc start stop, κ₀ (c.lift (path t)) = q
  smooth : ∀ t ∈ Ioo start stop, ∀ᶠ x in 𝓝 (path t), ContDiffAt ℝ ∞ (a.coord ∘ κ₀ ∘ c.lift) x
  cont : ∀ t ∈ Ioo start stop, ContinuousAt (κ₀ ∘ c.lift) (path t)
  dim : Module.finrank ℝ H = Module.finrank ℝ V + Module.finrank ℝ V
  charts : ∀ t ∈ Ioo start stop, FlowAt transport (a.coord ∘ κ₀ ∘ c.lift) path t
  shooting : ∀ t (ht : t ∈ Ioo start stop) u (hu : u ∈ Ioo start stop), t ≠ u →
    Shooting (charts t ht).toTimeChart (charts u hu).toTimeChart (u-t)

def GeodesicSegment.toChord [FiniteDimensional ℝ E] (S : GeodesicSegment K c w₀ κ₀ a q)
    (hk : IsClosed K) (hout : ∀ x ∉ K, ∀ v, w₀ (x,v) = 0)
    (hs : ∀ v, ContDiff ℝ ∞ (fun x => w₀ (x,v))) :
    Chord K V (Form E) w₀ κ₀ a q := by
  have regular (z : E × V) (hz : z.1 ∉ K) : Regular c.fields (w₀ ∘ c.lift) z := by
    refine ⟨_,c.member 0 contDiff_const,?_⟩
    filter_upwards [continuousAt_fst.tendsto.eventually (hk.isOpen_compl.eventually_mem hz)]
      with x hx
    exact (hout _ hx _).trans (map_zero _).symm
  exact {
    a := S.start
    b := S.stop
    w := w₀ ∘ c.lift
    P := c.fields
    ev := c.ev
    γ := S.path
    η := S.transport.X ∘ S.path
    ι := c.lift
    D := fun t => fderiv ℝ (a.coord ∘ κ₀ ∘ c.lift) (S.path t)
    cover := S.cover
    equiv := fun _ _ => Eventually.of_forall fun _ => ⟨c.push,c.pull hs⟩
    enters := regular _ S.enters
    leaves := regular _ S.leaves
    motion := fun t ht => (S.charts t ht).motion
      (S.velocity t (Ioo_subset_Icc_self ht)).continuousAt
      ((isOpen_Ioo.eventually_mem ht).mono fun r hr =>
        congrArg a.coord ((S.chord r (Ioo_subset_Icc_self hr)).trans
          (S.chord t (Ioo_subset_Icc_self ht)).symm))
    lift := S.velocity
    chord := S.chord
    smooth := S.smooth
    cont := S.cont
    diff := fun t ht => (S.smooth t ht).self_of_nhds.hasStrictFDerivAt (by simp)
    sub := fun t ht => (S.charts t ht).toTimeChart.sub
    dim := S.dim
    variational := fun t ht u hu hne => (S.shooting t ht u hu hne).variation
    sep := c.separates
    pol := c.polynomial
    repr := c.repr
    member := c.member }

end
end OnePatch.Physical.Geometry.Contour
