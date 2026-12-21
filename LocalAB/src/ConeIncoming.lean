import ConeMarked

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology MeasureTheory Boxes
open OnePatch.Geometry OnePatch.Elimination OnePatch.Boundary OnePatch.Projection OnePatch.Ray
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 6500000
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

variable {Q ι : Type} [FiniteDimensional ℝ E] [MeasurableSpace E] [Fintype ι]
    {f : E → RankTwo.Tensor E} {γ : Ray.Family E Q} {g : RankTwo.Frame E} {O : Set E}
    (e : Basis ι ℝ E) (vol : Measure O) [vol.IsOpenPosMeasure]


include m in
/-- Reduction with smooth frame data, angular germ and cells. The marked cone equation has been eliminated. -/
theorem cone_injective [T2Space G] [PreconnectedSpace G] [NoncompactSpace G]
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
    {u : E × Vel E → ℝ} (hn : 1 < Module.rank ℝ E)
    (hg : Geodesic γ g) (cover : Covers γ O) (hf : Continuous f)
    (hs : RankTwo.Symmetric f) (weak : Weak e vol γ g f) (hi : Integrable (energy e f) vol)
    (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hp : Ray.Primitive γ (Ray.eval f) u) (hu : Continuous u)
    (hsm : ∀ v, ContDiff ℝ ∞ (fun x => u (x,v)))
    (hz : ray γ (Ray.eval f) = 0) (s : Sampler E 1)
    (hK : IsCompact K) (hout : ∀ x ∉ K, ∀ v, u (x,v) = 0)
    (κ : E × Vel E → G) (hκ : ContinuousOn κ (K ×ˢ univ))
    (atlas : ∀ p : G, Atlas.Patch G H p)
    (segments : ∀ p, ∀ q ∈ κ '' (K ×ˢ univ), (atlas p).block ∈ 𝓝 q →
      Σ c : VelocityChart E V, GeodesicSegment K c (remainder s u) κ (atlas p) q)
    (ivp : SmoothIVP (Site Z))
    (analysis : ∀ p q, ∀ hq : q ∈ κ '' (K ×ˢ univ), ∀ hi : (atlas p).block ∈ 𝓝 q,
      let r := (incoming_chords s hK hout hsm κ hκ atlas segments).charts p q hq hi
      let v := (segments p q hq hi).1
      let T := (segments p q hq hi).2.transport
      ∀ t ∈ Ioo r.a r.b, (∀ᶠ u in 𝓝 t, u ≠ t → Regular r.P r.w (r.γ u)) →
        AngularAt r t ∧
        (∀ᶠ x in 𝓝 (r.γ t).1, ContDiffAt ℝ ∞ T.g.σ x) ∧
        (∀ᶠ x in 𝓝 (r.γ t).1, ContDiffAt ℝ ∞ T.g.Γ x) ∧
        (T.g.σ (r.γ t).1).IsInvertible ∧
        ∀ A b a, OneSided r t A b a →
          ∃ C : ContactChart Z v.ev (r.γ t) b, ContactChart.Adapted v (r.γ t) b T.g.σ C ∧
            ExtensionCells μ ν (C.difference r.w a)) :
    ∀ x ∈ closure O, f x = 0 := by
  apply incoming_injective μ ν m e vol hn hg cover hf hs weak hi hc hp hu hsm hz s hK hout
    κ hκ atlas segments ivp
  intro p q hq hblock r t ht his
  obtain ⟨ang,hσ,hΓ,hinv,aux⟩ := analysis p q hq hblock t ht his
  refine ⟨ang,?_⟩
  intro A b a h
  obtain ⟨C,ad,cells⟩ := aux A b a h
  exact ⟨C,(segments p q hq hblock).2.transport.marked ad a h.2.2.2.2.2.2.1 hσ hΓ hinv cells⟩

end
end OnePatch.Physical.Geometry.Contour
