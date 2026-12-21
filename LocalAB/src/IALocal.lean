import IACompare
import IAResult
import IRIndependent

namespace OnePatch.Physical.Geometry.Contour

open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Metric Glancing RayBall
variable [FiniteDimensional ℝ E] {σ τ : E → E →L[ℝ] E} {f k : E → RankTwo.Tensor E}
    {U : Set E} {φ : ℝ × (E × E) → E × E}

variable {ι : Type} [Fintype ι]

/-- Local frame version for any complete extension of the geodesic flow. -/
theorem local_injective (e : OrthonormalBasis ι ℝ E)
    (dim : Module.finrank ℝ E = 3)
    (ho : IsOpen U) (hu : closedBall (0:E) 1 ⊆ U)
    (hσ : ContDiffOn ℝ ∞ σ U) (hinv : ∀ x ∈ U, (σ x).IsInvertible)
    (hf : ContDiffOn ℝ ∞ f U)
    (hs : ∀ x ∈ U, ∀ v w, pair (f x) v w = pair (f x) w v)
    (sol : CovariantSolenoidal e (leviFrame σ) f (ball (0:E) 1))
    (pos : ∀ z : E × E, z.1 ∈ sphere (0:E) 1 → ‖z.2‖ = 1 →
      along (leviFrame σ) ballFunction z = 0 →
      0 < fderiv ℝ (along (leviFrame σ) ballFunction) z (geodesicField (leviFrame σ) z))
    (H : GlobalFlow (leviFrame σ) φ)
    (he : Escapes φ) (hn : ClosedNoConjugate φ) (hz : ZeroData φ f) :
    ∀ x ∈ closedBall (0:E) 1, f x = 0 := by
  obtain ⟨τ,k,ht,hi,hk,hsk,ha⟩ := extend_ball ho hu hσ hinv hf hs
  have skew (x v : E) : ⟪v,(leviFrame τ).Γ x v v⟫ = 0 := by linarith [leviFrame_metric τ x v v v]
  have hc := leviFrame_smooth ht hi
  have H' : GlobalFlow (leviFrame τ) φ := flow_congr (fun x hx => (ha x hx).1.symm) H
  have G : GlobalFlow (leviFrame τ) (flow (leviFrame τ)) := flow_spec ht hc skew
  have h := independence H' G ht hc
  have ez : ZeroData φ k := data_congr (fun x hx => (ha x hx).2.eq_of_nhds) hz
  have hv := simple_ball_injective e dim ht hi hk hsk (solenoidal_congr ha sol)
    (boundary_congr (fun x hx => (ha x hx).1) pos) (h.1.mp he) (h.2.1.mp hn) ((h.2.2 k).mp ez)
  intro x hx
  exact (ha x hx).2.eq_of_nhds.symm.trans (hv x hx)

/-- The closed unit ball in a three-dimensional Euclidean space, with a
variable metric and a tensor smooth on an arbitrary open neighborhood. -/
theorem tensor_tomography (e : OrthonormalBasis ι ℝ E)
    (dim : Module.finrank ℝ E = 3)
    (ho : IsOpen U) (hu : closedBall (0:E) 1 ⊆ U)
    (hσ : ContDiffOn ℝ ∞ σ U) (hinv : ∀ x ∈ U, (σ x).IsInvertible)
    (hf : ContDiffOn ℝ ∞ f U)
    (hs : ∀ x ∈ U, ∀ v w, pair (f x) v w = pair (f x) w v)
    (sol : CovariantSolenoidal e (leviFrame σ) f (ball (0:E) 1))
    (pos : ∀ z : E × E, z.1 ∈ sphere (0:E) 1 → ‖z.2‖ = 1 →
      along (leviFrame σ) ballFunction z = 0 →
      0 < fderiv ℝ (along (leviFrame σ) ballFunction) z (geodesicField (leviFrame σ) z))
    (he : Escapes (flow (leviFrame σ))) (hn : ClosedNoConjugate (flow (leviFrame σ)))
    (hz : ZeroData (flow (leviFrame σ)) f) :
    ∀ x ∈ closedBall (0:E) 1, f x = 0 :=
  local_injective e dim ho hu hσ hinv hf hs sol pos (local_flow ho hu hσ hinv) he hn hz

end
end OnePatch.Physical.Geometry.Contour
