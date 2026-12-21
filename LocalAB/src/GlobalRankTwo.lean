import ChartLift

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

open OnePatch.RankTwo
section Charts
variable {G H : Type} [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The charts are only needed on chords through exceptional phase points. -/
structure Enlarged (G H V W : Type) [TopologicalSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (s : Sampler E 1) (u : E × Vel E → ℝ) where
  K : Set E
  compact : IsCompact K
  outside : ∀ x ∉ K, ∀ v, u (x,v) = 0
  κ : E × Vel E → G
  cont : ContinuousOn κ (exceptional (remainder s u) 1)
  atlas : ∀ p : G, Atlas.Patch G H p
  charts : ∀ p, ∀ q ∈ κ '' exceptional (remainder s u) 1, (atlas p).block ∈ 𝓝 q →
    Nonempty (MarkedChart μ ν V W (remainder s u) κ (atlas p) q)

def Enlarged.extension (m : Measure (Site Z)) [m.IsAddHaarMeasure]
    [FiniteDimensional ℝ E] {s : Sampler E 1} {u : E × Vel E → ℝ}
    (r : Enlarged μ ν G H V W s u) : Reduction.Extension G H V W s u where
  K := r.K
  compact := r.compact
  outside := r.outside
  κ := r.κ
  cont := r.cont
  atlas := r.atlas
  charts p q hh hi := (r.charts p q hh hi).map (fun ch => MarkedChart.liftChart μ ν m ch)
end Charts

variable {Q ι : Type} [FiniteDimensional ℝ E] [MeasurableSpace E] [Fintype ι]
    {f : E → RankTwo.Tensor E} {γ : Ray.Family E Q} {g : RankTwo.Frame E} {O : Set E}
    (e : Basis ι ℝ E) (vol : Measure O) [vol.IsOpenPosMeasure]

include m in
/-- Conditional global implication. The contact data must be constructed
from the metric and primitive to apply this to a simple manifold. -/
theorem conditional_injective {G H V W : Type} [TopologicalSpace G]
    [T2Space G] [PreconnectedSpace G] [NoncompactSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {u : E × Vel E → ℝ} (hn : 1 < Module.rank ℝ E)
    (hg : Geodesic γ g) (cover : Covers γ O) (hf : Continuous f)
    (hs : RankTwo.Symmetric f) (weak : Weak e vol γ g f) (hi : Integrable (energy e f) vol)
    (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hp : Ray.Primitive γ (Ray.eval f) u) (hu : Continuous u)
    (hsm : ∀ v, ContDiff ℝ ∞ (fun x => u (x,v)))
    (ext : ∀ s : Sampler E 1, (∀ x ∈ γ.bd, ∀ v, u (x,v) = 0) →
      Nonempty (Enlarged μ ν G H V W s u))
    (hz : ray γ (Ray.eval f) = 0) :
    ∀ x ∈ closure O, f x = 0 := by
  exact RankTwo.injective (G := G) (H := H) (V := V) (W := W) e vol hn hg cover hf hs
    weak hi hc hp hu hsm (fun s hb => (ext s hb).map (fun r => Enlarged.extension μ ν m r)) hz

end
end OnePatch.Physical.Geometry.Contour
