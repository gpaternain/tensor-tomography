import RCellAnalytic
import JInitial
import JAngular
import JGeometry
import SAdapted
import SCTransport
import SISolve

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology MeasureTheory Boxes
open OnePatch.Geometry OnePatch.Elimination OnePatch.Boundary OnePatch.Projection OnePatch.Ray
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 9000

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



include μ ν m in
/-- A rank-two theorem with geometric charts independent of the primitive. -/
theorem smooth_chords_injective [T2Space G] [PreconnectedSpace G] [NoncompactSpace G]
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
    {u : E × Vel E → ℝ} (hn : 1 < Module.rank ℝ E)
    (hg : Geodesic γ g) (cover : Covers γ O) (hf : Continuous f)
    (hs : RankTwo.Symmetric f) (weak : Weak e vol γ g f) (hi : Integrable (energy e f) vol)
    (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hp : Ray.Primitive γ (Ray.eval f) u) (P : SmoothPrimitive u)
    (hz : ray γ (Ray.eval f) = 0) (s : Sampler E 1)
    (hK : IsCompact K) (hout : ∀ x ∉ K, ∀ v, u (x,v) = 0)
    (hzero : ∀ x ∉ closure O, ∀ v, Ray.remainder s u (x,v) = 0)
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    (hinv : ∀ x, (g.σ x).IsInvertible)
    (κ : E × Vel E → G) (hκ : ContinuousOn κ (K ×ˢ univ))
    (atlas : ∀ p : G, Atlas.Patch G H p)
    (segments : ∀ p, ∀ q ∈ κ '' (K ×ˢ univ), (atlas p).block ∈ 𝓝 q →
      Σ c : VelocityChart E V, {S : GeodesicSegment K c 0 κ (atlas p) q // S.transport.g = g})
    (dim : Module.finrank ℝ E = 2 + Module.finrank ℝ Z)
    (hZ : Module.finrank ℝ Z = 1) :
    ∀ x ∈ closure O, f x = 0 := by
  let chords : ∀ p, ∀ q ∈ κ '' (K ×ˢ univ), (atlas p).block ∈ 𝓝 q →
      Σ c : VelocityChart E V, GeodesicSegment K c (remainder s u) κ (atlas p) q :=
    fun p q hq hb =>
      let r := segments p q hq hb
      ⟨r.1,r.2.val.ofPrimitive r.2.property s P hg cover hf hσ.continuous hΓ.continuous hc hp hzero⟩
  apply spray_model_injective μ ν m e vol hn hg cover hf hs weak hi hc hp P.continuous
    P.samples hz s hK hout κ hκ atlas chords (smooth_ivp _) dim
  intro p q hq hb r v T t ht his
  have hs₀ : ∀ᶠ x in 𝓝 (r.γ t).1, ContDiffAt ℝ ∞ T.g.σ x :=
    Filter.Eventually.of_forall fun _ => hσ.contDiffAt
  have hg₀ : ∀ᶠ x in 𝓝 (r.γ t).1, ContDiffAt ℝ ∞ T.g.Γ x :=
    Filter.Eventually.of_forall fun _ => hΓ.contDiffAt
  refine ⟨hs₀,hg₀,hinv _,?_⟩
  intro b C ad _
  refine SprayPatch.model_at_mark hZ (smooth_ivp _) T ad hs₀ hg₀ (hinv _) (P.chart s v _)
    (γ₀ := r.γ) (a := t) rfl ?_ his
  filter_upwards [isOpen_Ioo.eventually_mem ht] with τ hτ
  exact (chords p q hq hb).2.velocity τ (Ioo_subset_Icc_self hτ)

end
end OnePatch.Physical.Geometry.Contour
