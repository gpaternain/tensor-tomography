import SNResult
import SGReflection
import SGBox

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology MeasureTheory Boxes
open OnePatch.Geometry OnePatch.Elimination OnePatch.Boundary OnePatch.Projection OnePatch.Ray
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 9000

variable {E V : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]



variable {G H : Type} [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
   {w₀ : E × Vel E → ℝ} {κ₀ : E × Vel E → G} {p q : G} {c : Atlas.Patch G H p}


open OnePatch.RankTwo
variable {K : Set E}

variable {Q ι : Type} [FiniteDimensional ℝ E] [MeasurableSpace E] [Fintype ι]
    {f : E → RankTwo.Tensor E} {γ : Ray.Family E Q} {g : RankTwo.Frame E} {O : Set E}
    (e : Basis ι ℝ E) (vol : Measure O) [vol.IsOpenPosMeasure]



open BoundaryJet


/-- The geometric inputs are independent of the tensor. Strictly convex
glancing is encoded by the paired endpoint times in Glancing.Boxes.
Nonconjugacy on the extension enters via RayCoordinates.transverse. -/
theorem frame_injective [BorelSpace E] [IsFiniteMeasure vol] [T2Space G] [PreconnectedSpace G] [NoncompactSpace G]
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
    (dim : Module.finrank ℝ E = 3)
    (hg : Geodesic γ g) (cover : Covers γ O) (hf : ContDiff ℝ ∞ f)
    (hs : RankTwo.Symmetric f) (weak : Weak e vol γ g f)
    (paths : ∀ q, Continuous (rayPoint γ q)) (boxes : Glancing.Boxes γ O)
    (hz : ray γ (Ray.eval f) = 0)
    (ho : IsOpen O) (bd : Defining O) (rim_bd : rim O ⊆ γ.bd)
    (hpaths : ∀ q, ∀ t ∈ Icc 0 (γ.len q), (γ.path q t).1 ∈ closure O)
    (hK : IsCompact K) (hsub : closure O ⊆ interior K)
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    (hinv : ∀ x, (g.σ x).IsInvertible)
    (κ : E × Vel E → G) (hκ : ContinuousOn κ (K ×ˢ univ))
    (atlas : ∀ p : G, Atlas.Patch G H p)
    (dv : Module.finrank ℝ V = 2) (dh : Module.finrank ℝ H = 4)
    (coords : ∀ p, ∀ q ∈ κ '' (K ×ˢ univ), (atlas p).block ∈ 𝓝 q →
      ∃ c : VelocityChart E V, Nonempty (RayCoordinates K g c κ (atlas p) q)) :
    ∀ x ∈ closure O, f x = 0 := by
  have hc (q : Q) : Continuous (fun t => Ray.eval f (γ.path q t)) :=
    (Glancing.ambient_smooth hf).continuous.comp (paths q)
  have localU := boxes.local_primitive (Glancing.square_root_extension _) hf hc hz
  exact coordinates_injective e vol dim hg cover hf hs weak hc localU hz ho bd rim_bd
    hpaths hK hsub hσ hΓ hinv κ hκ atlas dv dh coords

end
end OnePatch.Physical.Geometry.Contour
