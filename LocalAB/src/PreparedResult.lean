import Dichotomy
import NormalizedChart
import UniformCircle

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

variable {Q ι : Type} [FiniteDimensional ℝ E] [MeasurableSpace E] [Fintype ι]
    {f : E → RankTwo.Tensor E} {γ : Ray.Family E Q} {g : RankTwo.Frame E} {O : Set E}
    (e : Basis ι ℝ E) (vol : Measure O) [vol.IsOpenPosMeasure]

include m in
/-- Reduction to a quantified local real-slope problem. -/
theorem prepared_injective [T2Space G] [PreconnectedSpace G] [NoncompactSpace G]
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] {u : E × Vel E → ℝ} (hn : 1 < Module.rank ℝ E)
    (hg : Geodesic γ g) (cover : Covers γ O) (hf : Continuous f)
    (hs : RankTwo.Symmetric f) (weak : Weak e vol γ g f) (hi : Integrable (energy e f) vol)
    (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hp : Ray.Primitive γ (Ray.eval f) u) (hu : Continuous u)
    (hsm : ∀ v, ContDiff ℝ ∞ (fun x => u (x,v)))
    (hz : ray γ (Ray.eval f) = 0) (s : Sampler E 1)
    (hK : IsCompact K) (hout : ∀ x ∉ K, ∀ v, u (x,v) = 0)
    (d : Chords G H V W K (remainder s u))
    (ivp : SmoothIVP (Site Z))
    (analysis : ∀ p q, ∀ hq : q ∈ d.κ '' (K ×ˢ univ), ∀ hi : (d.atlas p).block ∈ 𝓝 q,
      let r := d.charts p q hq hi
      ∀ t ∈ Ioo r.a r.b, (∀ᶠ u in 𝓝 t, u ≠ t → Regular r.P r.w (r.γ u)) →
        AngularAt r t ∧ ∀ A b a, OneSided r t A b a →
          ∃ C : ContactChart Z r.ev (r.γ t) b, Prepared μ ν (C.difference r.w a)) :
    ∀ x ∈ closure O, f x = 0 := by
  apply all_chords_injective μ ν m e vol hn hg cover hf hs weak hi hc hp hu hsm hz s hK hout d
  intro p q hq hblock r t ht his
  obtain ⟨ang,chart⟩ := analysis p q hq hblock t ht his
  refine ⟨ang,?_⟩
  intro A b a h
  obtain ⟨C,data⟩ := chart A b a h
  obtain ⟨ha,hp,_,_,_,_,_,_,hne⟩ := h
  exact realize_contact μ ν ivp ha hp hne C data

end
end OnePatch.Physical.Geometry.Contour
