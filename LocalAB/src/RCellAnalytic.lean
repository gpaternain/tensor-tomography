import RCellInjective
import UniformTaylor

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology MeasureTheory Boxes
open OnePatch.Geometry OnePatch.Elimination OnePatch.Boundary OnePatch.Projection OnePatch.Ray
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 350000

variable {E V W Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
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


/-- The real Fourier data already used for angular regularity supply
the only continuation hypothesis in the global theorem. -/
theorem SingleExtension.of_fourier {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {m p : ℕ} {α : Measure (Fin p → ℝ)} [IsProbabilityMeasure α]
    {F : Space Z → ℝ × Z → ℂ} {w : (Fin p → ℂ) → Y}
    {u : (Fin m → ℝ) → (Fin p → ℝ) → ℂ} (hw : AnalyticAt ℂ w 0)
    (data : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ c : Spectrum m p → ℂ, RealFourierData α w u t c)
    (A : Space Z →L[ℝ] (Fin m → ℝ)) (B : (ℝ × Z) →L[ℝ] (Fin p → ℝ))
    (hB : ‖B‖ ≤ 1) {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (he : ∀ x ∈ Metric.ball 0 r, ∀ y ∈ Metric.ball 0 a, u (A x) (B y) = F x y) :
    SingleExtension F := by
  obtain ⟨ρ,P,G,_,_,h⟩ := uniform_extension hw data A B hB hr ha he
  exact ⟨8/ρ,ρ,min r 1,P,p,chartSlope B,G,h _ le_rfl⟩

include μ ν m in
/-- A finite angular ball suffices, with base smoothness inherited from
the original primitive at fixed velocities. -/
theorem analytic_injective [T2Space G] [PreconnectedSpace G] [NoncompactSpace G]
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
    (dim : Module.finrank ℝ E = 2 + Module.finrank ℝ Z)
    (analysis : ∀ p q, ∀ hq : q ∈ κ '' (K ×ˢ univ), ∀ hi : (atlas p).block ∈ 𝓝 q,
      let r := (incoming_chords s hK hout hsm κ hκ atlas segments).charts p q hq hi
      let v := (segments p q hq hi).1
      let T := (segments p q hq hi).2.transport
      ∀ t ∈ Ioo r.a r.b, (∀ᶠ u in 𝓝 t, u ≠ t → Regular r.P r.w (r.γ u)) →
        (∃ b : ℝ, 0 < b ∧ ∀ᶠ x in 𝓝 (r.γ t).1,
          AnalyticOnNhd ℝ (fun v => r.w (x,v)) (Metric.ball (r.γ t).2 b)) ∧
        (∀ᶠ x in 𝓝 (r.γ t).1, ContDiffAt ℝ ∞ T.g.σ x) ∧
        (∀ᶠ x in 𝓝 (r.γ t).1, ContDiffAt ℝ ∞ T.g.Γ x) ∧
        (T.g.σ (r.γ t).1).IsInvertible ∧
        ∀ A b a, OneSided r t A b a →
          ∀ C : ContactChart Z v.ev (r.γ t) b, ContactChart.Adapted v (r.γ t) b T.g.σ C →
            T.NormalAt C.χ (r.γ t).1 → SingleExtension (C.difference r.w a)) :
    ∀ x ∈ closure O, f x = 0 := by
  apply cell_injective μ ν m e vol hn hg cover hf hs weak hi hc hp hu hsm hz s hK hout
    κ hκ atlas segments ivp dim
  intro p q hq hblock r v T t ht his
  obtain ⟨⟨b,hb,ha⟩,rest⟩ := analysis p q hq hblock t ht his
  refine ⟨⟨Metric.ball (r.γ t).2 b,(convex_ball _ _).isPreconnected,
    Metric.isOpen_ball,Metric.mem_ball_self hb,?_,ha⟩,rest⟩
  intro w _
  exact Eventually.of_forall fun _ => (normalized_smooth s hsm (v.θ w)).contDiffAt

end
end OnePatch.Physical.Geometry.Contour
