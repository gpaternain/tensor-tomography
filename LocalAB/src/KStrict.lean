import KGlancing
import KPower
import NFrame
import KBoundary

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

variable {Q : Type} [FiniteDimensional ℝ E] {k : ℕ}
    {f : E → E [×(k+1)]→L[ℝ] ℝ} {γ : Ray.Family E Q} {g : RankTwo.Frame E} {O : Set E}

open BoundaryJet Glancing
open scoped RealInnerProductSpace

/-- The geodesic field supplies the primitive at glancing and the
flow on the enlarged set supplies the charts for propagation. -/
theorem tensor_strict_potential [T2Space G] [PreconnectedSpace G] [NoncompactSpace G]
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
    (dim : 2 ≤ Module.finrank ℝ E)
    (hg : Geodesic γ g) (cover : Covers γ O) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x ∈ O, Polarization.Symmetric (f x))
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
    (dv : Module.finrank ℝ E = 1 + Module.finrank ℝ V)
    (dh : Module.finrank ℝ H = Module.finrank ℝ V + Module.finrank ℝ V)
    (coords : ∀ p, ∀ q ∈ κ '' (K ×ˢ univ), (atlas p).block ∈ 𝓝 q →
      ∃ c : VelocityChart E V, Nonempty (RayCoordinates K g c κ (atlas p) q)) :
    ∃ a : E → E [×k]→L[ℝ] ℝ, (∀ x, Polarization.Symmetric (a x)) ∧ ContDiff ℝ ∞ a ∧
      (∀ x ∈ γ.bd, a x = 0) ∧ EqOn f (Covariant.ds g a) O := by
  have hOK : closure O ⊆ K := hsub.trans interior_subset
  have hO := hK.of_isClosed_subset isClosed_closure hOK
  obtain ⟨φ,hφ,_,hc,hu,ode⟩ :=
    ambient_flow hg paths hO hpaths hσ hΓ skew
  have boxes := boxes_of_flow bd (fun x => (ends x).mp) length hpaths hσ hφ hc hu ode
  have ho : IsOpen O := by
    rw [show O = ρ ⁻¹' Iio (0:ℝ) from Set.ext bd.2.1]
    exact isOpen_Iio.preimage bd.1.continuous
  have hc' (q : Q) : Continuous (fun t => Ray.eval f (γ.path q t)) :=
    (VelocityChart.tensor_diagonal_smooth hf).continuous.comp (paths q)
  have localU := boxes.tensor_local_primitive (Glancing.square_root_extension _) hf hc' hz
  obtain ⟨u,hp,⟨P⟩⟩ := localU.assemble hO hpaths
  apply tensor_boundary_potential (V := V) dim hg cover hf hs hc' hp (P.tensor_power k) hz ho
    bd.defining (fun x hx => (ends x).mpr ((bd.rim_iff x).mp hx)) hpaths hK hsub hσ hΓ hinv κ hκ atlas
  intro p q hq hb
  apply Classical.choice
  obtain ⟨v,⟨S⟩⟩ := coords p q hq hb
  obtain ⟨T,hT⟩ := S.segment dv dh
  exact ⟨v,⟨T,hT⟩⟩

end
end OnePatch.Physical.Geometry.Contour
