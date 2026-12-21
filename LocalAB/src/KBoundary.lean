import KBFlat
import KExtend
import KFrame
import SBDefining

/-! Boundary reduction at arbitrary positive tensor rank. Vanishing of
the ray integrals implies that all jets of the normalized primitive
vanish at the boundary. This gives a compactly supported extension for
the geometric argument on the enlarged family of chords. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology
open OnePatch.Boundary OnePatch.Projection OnePatch.Ray OnePatch.RankTwo BoundaryJet
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 220000

variable {E V G H Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ E] {k : ℕ}
    {f : E → E [×(k+1)]→L[ℝ] ℝ} {γ : Ray.Family E Q} {g : RankTwo.Frame E} {O K : Set E}

theorem tensor_boundary_potential [T2Space G] [PreconnectedSpace G] [NoncompactSpace G]
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
    {u : E × Vel E → ℝ} (dim : 2 ≤ Module.finrank ℝ E)
    (hg : Geodesic γ g) (cover : Covers γ O) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x ∈ O, Polarization.Symmetric (f x))
    (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hp : Ray.Primitive γ (Ray.eval f) u) (P : TensorPrimitive k u)
    (hz : ray γ (Ray.eval f) = 0)
    (ho : IsOpen O) (bd : Defining O) (rim_bd : rim O ⊆ γ.bd)
    (hpaths : ∀ q, ∀ t ∈ Icc 0 (γ.len q), (γ.path q t).1 ∈ closure O)
    (hK : IsCompact K) (hsub : closure O ⊆ interior K)
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    (hinv : ∀ x, (g.σ x).IsInvertible)
    (κ : E × Vel E → G) (hκ : ContinuousOn κ (K ×ˢ univ))
    (atlas : ∀ p : G, Atlas.Patch G H p)
    (segments : ∀ p, ∀ q ∈ κ '' (K ×ˢ univ), (atlas p).block ∈ 𝓝 q →
      Σ c : VelocityChart E V, {S : GeodesicSegment K c 0 κ (atlas p) q // S.transport.g = g}) :
    ∃ a : E → E [×k]→L[ℝ] ℝ, (∀ x, Polarization.Symmetric (a x)) ∧ ContDiff ℝ ∞ a ∧
      (∀ x ∈ γ.bd, a x = 0) ∧ EqOn f (Covariant.ds g a) O := by
  have hn : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < Module.finrank ℝ E from dim)
  obtain ⟨s⟩ := Projection.sampler (E := E) k
  have jets := BoundaryJet.tensor_flat P s hg cover ho hσ hΓ hc hp hz
    (bd.hypersurface hn (fun x _ => hinv x)) rim_bd
  obtain ⟨u',⟨P'⟩,hp',hout,hzero⟩ := P.extend s hp hpaths hsub
    (fun x hx hb v hv j => jets j x ⟨hx,hb⟩ v hv)
  exact tensor_chords_potential dim hg cover hf.continuous hs hc hp' P' hz s hK hout hzero
    hσ hΓ hinv κ hκ atlas segments

end
end OnePatch.Physical.Geometry.Contour

