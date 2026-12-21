import IVTarget
import IVLevi
import IRResult
import IRFlow
import BRResult

/-! Reduction of the solenoidal injectivity theorem on the ball to
the construction of coordinates for the extended rays. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology MeasureTheory Boxes
open OnePatch.Geometry OnePatch.Elimination OnePatch.Boundary OnePatch.Projection OnePatch.Ray
open OnePatch.RankTwo Metric Glancing RayBall
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 9000

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fact (Module.finrank ℝ E = 2 + 1)] [Fintype ι]
    {σ : E → E →L[ℝ] E} {f : E → RankTwo.Tensor E}

/-- Vanishing of a solenoidal two-tensor with zero data, given ray
coordinates on an enlargement of the ball. The smooth frame determines
both the Levi-Civita connection and the volume density. -/
theorem reduce_ball (e : OrthonormalBasis ι ℝ E)
    (dim : Module.finrank ℝ E = 3)
    (hσ : ContDiff ℝ ∞ σ) (hinv : ∀ x, (σ x).IsInvertible)
    (hf : ContDiff ℝ ∞ f) (hs : RankTwo.Symmetric f)
    (sol : CovariantSolenoidal e (leviFrame σ) f (ball (0:E) 1))
    (pos : ∀ z : E × E, z.1 ∈ sphere (0:E) 1 → ‖z.2‖ = 1 →
      along (leviFrame σ) ballFunction z = 0 →
      0 < fderiv ℝ (along (leviFrame σ) ballFunction) z (geodesicField (leviFrame σ) z))
    (he : Escapes (flow (leviFrame σ))) (hz : ZeroData (flow (leviFrame σ)) f)
    (coords : HasCoordinates (leviFrame σ)) :
    ∀ x ∈ closedBall (0:E) 1, f x = 0 := by
  let g := leviFrame σ
  have hsigma : ContDiff ℝ ∞ g.σ := hσ
  have hΓ : ContDiff ℝ ∞ g.Γ := leviFrame_smooth hσ hinv
  have metric := leviFrame_metric σ
  have skew (x v : E) : ⟪v,g.Γ x v v⟫ = 0 := by
    change ⟪v,(leviFrame σ).Γ x v v⟫ = 0
    linarith [metric x v v v]
  have hφ := flow_spec hsigma hΓ skew
  have bd := strict_ball pos
  obtain ⟨γ,R,hg,cover,paths,length,zero,ends,hpaths⟩ :=
    RayBall.family hφ.smooth hφ.init hφ.speed hφ.ode.self_of_nhds he hsigma bd hz
  obtain ⟨K,q₀,κ,hK,hsub,hκ,charts⟩ := coords
  letI := raySpace_connected dim q₀
  letI := raySpace_noncompact dim q₀
  have hd := frameDensity_smooth hsigma hinv
  have hp : ∀ x ∈ ball (0:E) 1, 0 < frameDensity g x :=
    fun x _ => frameDensity_pos hinv x
  have volume := frame_volume e hsigma hinv metric (leviFrame_torsion hinv)
  let μ := (Measure.addHaar : Measure E)
  letI := density_open μ isOpen_ball hd.continuous hp
  letI := density_finite μ isOpen_ball
    ((isCompact_closedBall (0:E) 1).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
    hd.continuous hp
  have hs' := solenoidal_of_covariant e hd hf hsigma (fun x _ => metric x)
    (fun x _ => volume x) sol
  have weak := weak_ball_density (γ := γ) e μ hp hd hf hs hsigma (by rw [ends]; exact fun _ h => h) hs'
  have hb (x : E) : x ∈ γ.bd ↔ ballFunction x = 0 := by rw [ends,ball_zero]
  rw [← closure_ball (0:E) one_ne_zero] at hpaths hsub ⊢
  exact strict_frame_injective e.toBasis _ dim hg cover hf hs weak paths length zero
    bd hb skew hpaths hK hsub hsigma hΓ hinv κ hκ rayAtlas
    (by simp [Angles]) (by simp [Four]) charts

end
end OnePatch.Physical.Geometry.Contour

