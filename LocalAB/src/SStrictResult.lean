import SInjective
import SGConvex
import SGFlow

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

open BoundaryJet Glancing
open scoped RealInnerProductSpace

/-- Solenoidal injectivity in dimension three under explicit geometric
hypotheses in an orthonormal frame. The original rays need no prescribed
glancing coordinates, primitive, exit times as functions of phase space,
or extension by zero. -/
theorem strict_frame_injective [BorelSpace E] [IsFiniteMeasure vol] [T2Space G] [PreconnectedSpace G] [NoncompactSpace G]
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
    (dim : Module.finrank ℝ E = 3)
    (hg : Geodesic γ g) (cover : Covers γ O) (hf : ContDiff ℝ ∞ f)
    (hs : RankTwo.Symmetric f) (weak : Weak e vol γ g f)
    (paths : ∀ q, Continuous (rayPoint γ q))
    {R : ℝ} (length : ∀ q, γ.len q ≤ R)
    (hz : ray γ (Ray.eval f) = 0)
    {ρ : E → ℝ} (bd : StrictBoundary g ρ O) (ends : ∀ x, x ∈ γ.bd ↔ ρ x = 0)
    (skew : ∀ x v, ⟪v,g.Γ x v v⟫ = 0)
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
  have hOK : closure O ⊆ K := hsub.trans interior_subset
  have hO := hK.of_isClosed_subset isClosed_closure hOK
  obtain ⟨φ,hφ,_,hc,hu,ode⟩ :=
    ambient_flow hg paths hO hpaths hσ hΓ skew
  have boxes := boxes_of_flow bd (fun x => (ends x).mp) length hpaths hσ hφ hc hu ode
  have ho : IsOpen O := by
    rw [show O = ρ ⁻¹' Iio (0:ℝ) from Set.ext bd.2.1]
    exact isOpen_Iio.preimage bd.1.continuous
  exact frame_injective e vol dim hg cover hf hs weak paths boxes hz ho bd.defining
    (fun x hx => (ends x).mpr ((bd.rim_iff x).mp hx)) hpaths hK hsub hσ hΓ hinv
    κ hκ atlas dv dh coords

end
end OnePatch.Physical.Geometry.Contour
