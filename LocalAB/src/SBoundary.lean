import SGeometry
import SBStep
import SBDefining
import SCExtend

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



variable {G H : Type} [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
   {w₀ : E × Vel E → ℝ} {κ₀ : E × Vel E → G} {p q : G} {c : Atlas.Patch G H p}


open OnePatch.RankTwo
variable {K : Set E}

variable {Q ι : Type} [FiniteDimensional ℝ E] [MeasurableSpace E] [Fintype ι]
    {f : E → RankTwo.Tensor E} {γ : Ray.Family E Q} {g : RankTwo.Frame E} {O : Set E}
    (e : Basis ι ℝ E) (vol : Measure O) [vol.IsOpenPosMeasure]



open BoundaryJet
/-- The primitive need only agree with the integrals on the original
rays. Its extension has no prescribed support or transport equation. -/
theorem boundary_injective [T2Space G] [PreconnectedSpace G] [NoncompactSpace G]
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
    {u : E × Vel E → ℝ} (dim : Module.finrank ℝ E = 3)
    (hg : Geodesic γ g) (cover : Covers γ O) (hf : ContDiff ℝ ∞ f)
    (hs : RankTwo.Symmetric f) (weak : Weak e vol γ g f) (hi : Integrable (energy e f) vol)
    (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hp : Ray.Primitive γ (Ray.eval f) u) (P : SmoothPrimitive u)
    (hz : ray γ (Ray.eval f) = 0)
    (ho : IsOpen O) (bd : Defining O) (rim_bd : rim O ⊆ γ.bd)
    (hpaths : ∀ q, ∀ t ∈ Icc 0 (γ.len q), (γ.path q t).1 ∈ closure O)
    (hK : IsCompact K) (hsub : closure O ⊆ interior K)
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    (hinv : ∀ x, (g.σ x).IsInvertible)
    (κ : E × Vel E → G) (hκ : ContinuousOn κ (K ×ˢ univ))
    (atlas : ∀ p : G, Atlas.Patch G H p)
    (segments : ∀ p, ∀ q ∈ κ '' (K ×ˢ univ), (atlas p).block ∈ 𝓝 q →
      Σ c : VelocityChart E V, {S : GeodesicSegment K c 0 κ (atlas p) q // S.transport.g = g})
    : ∀ x ∈ closure O, f x = 0 := by
  have hn : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank,dim]
    norm_num
  obtain ⟨s⟩ := Projection.sampler (E := E) 1
  have jets := BoundaryJet.flat P s hg cover ho hf hσ hΓ hc hp hz
    (bd.hypersurface hn (fun x _ => hinv x)) rim_bd
  obtain ⟨u',⟨P'⟩,hp',hout,hzero⟩ := P.extend s hp hpaths hsub
    (fun x hx hb v hv j => jets j x ⟨hx,hb⟩ v hv)
  exact smooth_chords_injective (Z := ℝ)
    (Module.finBasis ℝ (Coord ℝ)).addHaar volume (Module.finBasis ℝ (Site ℝ)).addHaar e vol hn hg cover hf.continuous
    hs weak hi hc hp' P' hz s hK hout hzero hσ hΓ hinv κ hκ atlas segments
    (by simpa using dim) (by simp)

end
end OnePatch.Physical.Geometry.Contour
