import SStrictResult
import BRCoordinates
import BRStrict
import BRFluxBall
import BRFluxCov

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

open OnePatch.RankTwo
variable {K : Set E}

variable {Q ι : Type} [FiniteDimensional ℝ E] [MeasurableSpace E] [Fintype ι]
    {f : E → RankTwo.Tensor E} {γ : Ray.Family E Q} {g : RankTwo.Frame E}
    [BorelSpace E] (e : OrthonormalBasis ι ℝ E)
open Metric Glancing
open scoped RealInnerProductSpace

/-- The coordinate theorem for a smooth three-ball. Its geometric inputs
include a frame on a neighborhood, the original maximal rays and a family
of forward ray coordinates on a larger domain. -/
theorem ball_injective [T2Space G] [PreconnectedSpace G] [NoncompactSpace G]
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
    (dim : Module.finrank ℝ E = 3)
    (hg : Geodesic γ g) (cover : Covers γ (ball (0:E) 1))
    (hf : ContDiff ℝ ∞ f) (hs : RankTwo.Symmetric f)
    (sol : CovariantSolenoidal e g f (ball (0:E) 1))
    (paths : ∀ q, Continuous (rayPoint γ q))
    {R : ℝ} (length : ∀ q, γ.len q ≤ R)
    (hz : ray γ (Ray.eval f) = 0)
    (pos : ∀ z : E × E, z.1 ∈ sphere (0:E) 1 → ‖z.2‖ = 1 → along g ballFunction z = 0 →
      0 < fderiv ℝ (along g ballFunction) z (geodesicField g z))
    (ends : γ.bd = sphere (0:E) 1)
    (metric : ∀ x v w u, ⟪u, g.Γ x v w⟫ = -⟪w, g.Γ x v u⟫)
    (hpaths : ∀ q, ∀ t ∈ Icc 0 (γ.len q), (γ.path q t).1 ∈ closedBall (0:E) 1)
    (hK : IsCompact K) (hsub : closedBall (0:E) 1 ⊆ interior K)
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    (hinv : ∀ x, (g.σ x).IsInvertible)
    {d : E → ℝ} (hd : ContDiff ℝ ∞ d) (hp : ∀ x ∈ ball (0:E) 1, 0 < d x)
    (volume : ∀ x ∈ ball (0:E) 1, ∀ i, coordDiv e (fun y => d y • g.σ y (e i)) x =
      d x * ∑ j, ⟪e j, g.Γ x (e j) (e i)⟫)
    (κ : E × Vel E → G) (hκ : ContinuousOn κ (K ×ˢ univ))
    (atlas : ∀ p : G, Atlas.Patch G H p)
    (dv : Module.finrank ℝ V = 2) (dh : Module.finrank ℝ H = 4)
    (coords : ∀ p, ∀ q ∈ κ '' (K ×ˢ univ), (atlas p).block ∈ 𝓝 q →
      ∃ c : VelocityChart E V, Nonempty (ExponentialCoordinates K g c κ (atlas p) q)) :
    ∀ x ∈ closedBall (0:E) 1, f x = 0 := by
  let μ := (Measure.addHaar : Measure E)
  letI := density_open μ isOpen_ball hd.continuous hp
  letI := density_finite μ isOpen_ball
    ((isCompact_closedBall (0:E) 1).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
    hd.continuous hp
  have hs' := solenoidal_of_covariant e hd hf hσ (fun x _ => metric x) volume sol
  have weak := weak_ball_density (γ := γ) e μ hp hd hf hs hσ (by rw [ends]; exact fun _ h => h) hs'
  have skew (x v : E) : ⟪v,g.Γ x v v⟫ = 0 := by linarith [metric x v v v]
  have hb (x : E) : x ∈ γ.bd ↔ ballFunction x = 0 := by rw [ends,ball_zero]
  rw [← closure_ball (0:E) one_ne_zero] at hpaths hsub ⊢
  refine strict_frame_injective e.toBasis _ dim hg cover hf hs weak paths length hz
    (strict_ball pos) hb skew hpaths hK hsub hσ hΓ hinv κ hκ atlas dv dh ?_
  intro p q hq hpq
  obtain ⟨c,⟨S⟩⟩ := coords p q hq hpq
  exact ⟨c,⟨S.toRay⟩⟩

end
end OnePatch.Physical.Geometry.Contour
