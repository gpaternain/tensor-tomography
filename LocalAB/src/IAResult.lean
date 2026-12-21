import IACoordinates
import ICSurround
import IVReduce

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

/-- Solenoidal injectivity for the smooth variable metric specified by
a frame on the ball. All ray and nonconjugacy conditions refer to the
original closed ball. -/
theorem simple_ball_injective (e : OrthonormalBasis ι ℝ E)
    (dim : Module.finrank ℝ E = 3)
    (hσ : ContDiff ℝ ∞ σ) (hinv : ∀ x, (σ x).IsInvertible)
    (hf : ContDiff ℝ ∞ f) (hs : RankTwo.Symmetric f)
    (sol : CovariantSolenoidal e (leviFrame σ) f (ball (0:E) 1))
    (pos : ∀ z : E × E, z.1 ∈ sphere (0:E) 1 → ‖z.2‖ = 1 →
      along (leviFrame σ) ballFunction z = 0 →
      0 < fderiv ℝ (along (leviFrame σ) ballFunction) z (geodesicField (leviFrame σ) z))
    (he : Escapes (flow (leviFrame σ))) (hn : ClosedNoConjugate (flow (leviFrame σ)))
    (hz : ZeroData (flow (leviFrame σ)) f) :
    ∀ x ∈ closedBall (0:E) 1, f x = 0 := by
  letI : Fact (Module.finrank ℝ E = 2 + 1) := ⟨dim⟩
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  have skew (x v : E) : ⟪v,(leviFrame σ).Γ x v v⟫ = 0 := by linarith [leviFrame_metric σ x v v v]
  have H : GlobalFlow (leviFrame σ) (flow (leviFrame σ)) :=
    flow_spec hσ (leviFrame_smooth hσ hinv) skew
  obtain ⟨_,_,_,h,hK,hsub,hi⟩ := surround_exists dim H he hσ (leviFrame_smooth hσ hinv)
    hinv (strict_ball pos) hn
  exact reduce_ball e dim hσ hinv hf hs sol pos he hz (h.coordinates hK hsub hi skew)

end
end OnePatch.Physical.Geometry.Contour
