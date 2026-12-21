import Contact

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

open OnePatch.RankTwo

variable {K : Set E}

/-- No regularity of an angular germ or availability of complex contour data
is assumed in this statement. -/
theorem find_contact [T2Space G] [PreconnectedSpace G] [NoncompactSpace G]
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ E] {u : E × Vel E → ℝ} (s : Sampler E 1)
    (hn : 1 < Module.rank ℝ E) (hK : IsCompact K) (hout : ∀ x ∉ K, ∀ v, u (x,v) = 0)
    (d : Chords G H V W K (remainder s u)) (hnz : remainder s u ≠ 0) :
    ∃ p q, ∃ hq : q ∈ d.κ '' (K ×ˢ univ), ∃ hi : (d.atlas p).block ∈ 𝓝 q,
      let r := d.charts p q hq hi
      ∃ t ∈ Ioo r.a r.b, r.bad = {t} ∧ Isolated r.P r.w r.γ r.η t := by
  letI := Fibre.connected hn
  have hk := inside_support s hK hout
  have hcompact := (Ray.compact s hK hout).image_of_continuousOn (d.cont.mono hk)
  have hne : (d.κ '' exceptional (remainder s u) 1).Nonempty := by
    by_contra h
    have hr : ∀ z, Regular (Fibre.fields E E 1) (remainder s u) z := by
      intro z
      by_contra hz
      exact h ⟨d.κ z,z,hz,rfl⟩
    apply hnz
    refine normalized_zero Fibre.unique hr s.proj ?_ (fun x => s.kill (fun v => u (x,v)))
    intro a ha x
    obtain ⟨b,hb⟩ := ha x
    rw [show (fun v => a (x,v)) = traceMap E 1 b from funext hb]
    exact s.fixes b
  obtain ⟨p,q,hq,β,ℓ,hi,hz,hside,hℓ,hd,hs⟩ := Atlas.support hcompact hne d.atlas
  have hq' := Set.image_mono (f := d.κ) hk hq
  exact ⟨p,q,hq',hi,(d.charts p q hq' hi).isolate hk hq hi hz hside hℓ hd hs⟩

variable {Q ι : Type} [FiniteDimensional ℝ E] [MeasurableSpace E] [Fintype ι]
    {f : E → RankTwo.Tensor E} {γ : Ray.Family E Q} {g : RankTwo.Frame E} {O : Set E}
    (e : Basis ι ℝ E) (vol : Measure O) [vol.IsOpenPosMeasure]

/-- A nonzero weakly solenoidal tensor with zero integrals would force
an isolated irregular germ in every such system of chords. -/
theorem obstruction [T2Space G] [PreconnectedSpace G] [NoncompactSpace G]
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
    {u : E × Vel E → ℝ} (hn : 1 < Module.rank ℝ E)
    (hg : Geodesic γ g) (cover : Covers γ O) (hf : Continuous f)
    (hs : RankTwo.Symmetric f) (weak : Weak e vol γ g f) (hi : Integrable (energy e f) vol)
    (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hp : Ray.Primitive γ (Ray.eval f) u) (hu : Continuous u)
    (hsm : ∀ v, ContDiff ℝ ∞ (fun x => u (x,v)))
    (hz : ray γ (Ray.eval f) = 0) (s : Sampler E 1)
    (hK : IsCompact K) (hout : ∀ x ∉ K, ∀ v, u (x,v) = 0)
    (d : Chords G H V W K (remainder s u)) (hnz : ∃ x ∈ closure O, f x ≠ 0) :
    ∃ p q, ∃ hq : q ∈ d.κ '' (K ×ˢ univ), ∃ hi : (d.atlas p).block ∈ 𝓝 q,
      let r := d.charts p q hq hi
      ∃ t ∈ Ioo r.a r.b, r.bad = {t} ∧ Isolated r.P r.w r.γ r.η t := by
  apply find_contact s hn hK hout d
  intro h
  have hb := Ray.boundary hp hu hz
  obtain ⟨x,hx,hnx⟩ := hnz
  apply hnx
  refine RankTwo.vanish e vol hg cover hf hs weak hi ?_ x hx
  let a : E → E [×1]→L[ℝ] ℝ := fun x => s.coeff (fun v => u (x,v))
  have he : u = Ray.eval a := by
    funext z
    exact sub_eq_zero.mp (congrFun h z)
  refine ⟨a,contDiff_iff_contDiffAt.mpr (fun x => s.smooth (w := u)
    (fun v => (hsm v).contDiffAt)),?_,?_⟩
  · intro x hx
    have h₀ : (fun i : s.points => u (x,i.val)) = 0 := funext (fun i => hb x hx i.val)
    exact (congrArg s.lift h₀).trans (map_zero _)
  · intro q t ht
    rw [← he]
    exact Ray.derivative hp hc q ht

end
end OnePatch.Physical.Geometry.Contour
