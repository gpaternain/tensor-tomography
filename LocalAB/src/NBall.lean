import NFrame
import NEnlargement
import NRCoordinates
import IABoundary

/-! Solenoidal injectivity for I₂ on a simple Riemannian ball of dimension n ≥ 3. -/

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
    [Fact (Module.finrank ℝ E = Module.finrank ℝ E - 1 + 1)] [Fintype ι]
    {σ : E → E →L[ℝ] E} {f : E → RankTwo.Tensor E}

/-- Vanishing of a solenoidal two-tensor with zero data, given ray
coordinates on an enlargement of the ball. The smooth frame determines
both the Levi-Civita connection and the volume density. -/
theorem reduce_ballN (e : OrthonormalBasis ι ℝ E)
    (dim : 3 ≤ Module.finrank ℝ E)
    (hσ : ContDiff ℝ ∞ σ) (hinv : ∀ x, (σ x).IsInvertible)
    (hf : ContDiff ℝ ∞ f) (hs : RankTwo.Symmetric f)
    (sol : CovariantSolenoidal e (leviFrame σ) f (ball (0:E) 1))
    (pos : ∀ z : E × E, z.1 ∈ sphere (0:E) 1 → ‖z.2‖ = 1 →
      along (leviFrame σ) ballFunction z = 0 →
      0 < fderiv ℝ (along (leviFrame σ) ballFunction) z (geodesicField (leviFrame σ) z))
    (he : Escapes (flow (leviFrame σ))) (hz : ZeroData (flow (leviFrame σ)) f)
    (coords : HasCoordinatesN (leviFrame σ)) :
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
  letI := raySpace_connectedN (le_trans (by decide : 2 ≤ 3) dim) q₀
  letI := raySpace_noncompactN (le_trans (by decide : 2 ≤ 3) dim) q₀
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
  exact strict_frame_injectiveN e.toBasis _ (le_trans (by decide : 2 ≤ 3) dim)
    hg cover hf hs weak paths length zero
    bd hb skew hpaths hK hsub hsigma hΓ hinv κ hκ rayAtlasN
    (by simp [AnglesN]; omega) (by simp [RayDim,AnglesN,two_mul]) charts

end
end OnePatch.Physical.Geometry.Contour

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
theorem simple_ball_injectiveN (e : OrthonormalBasis ι ℝ E)
    (dim : 3 ≤ Module.finrank ℝ E)
    (hσ : ContDiff ℝ ∞ σ) (hinv : ∀ x, (σ x).IsInvertible)
    (hf : ContDiff ℝ ∞ f) (hs : RankTwo.Symmetric f)
    (sol : CovariantSolenoidal e (leviFrame σ) f (ball (0:E) 1))
    (pos : ∀ z : E × E, z.1 ∈ sphere (0:E) 1 → ‖z.2‖ = 1 →
      along (leviFrame σ) ballFunction z = 0 →
      0 < fderiv ℝ (along (leviFrame σ) ballFunction) z (geodesicField (leviFrame σ) z))
    (he : Escapes (flow (leviFrame σ))) (hn : ClosedNoConjugate (flow (leviFrame σ)))
    (hz : ZeroData (flow (leviFrame σ)) f) :
    ∀ x ∈ closedBall (0:E) 1, f x = 0 := by
  letI : Fact (Module.finrank ℝ E = Module.finrank ℝ E - 1 + 1) := ⟨by omega⟩
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  have skew (x v : E) : ⟪v,(leviFrame σ).Γ x v v⟫ = 0 := by linarith [leviFrame_metric σ x v v v]
  have H : GlobalFlow (leviFrame σ) (flow (leviFrame σ)) :=
    flow_spec hσ (leviFrame_smooth hσ hinv) skew
  obtain ⟨_,_,_,h,hK,hsub,hi⟩ := surround_existsN (show 0 < Module.finrank ℝ E by omega) H he hσ (leviFrame_smooth hσ hinv)
    hinv (strict_ball pos) hn
  exact reduce_ballN e dim hσ hinv hf hs sol pos he hz (h.coordinatesN dim hK hsub hi skew)

end
end OnePatch.Physical.Geometry.Contour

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
theorem local_injectiveN (e : OrthonormalBasis ι ℝ E)
    (dim : 3 ≤ Module.finrank ℝ E)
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
  have hv := simple_ball_injectiveN e dim ht hi hk hsk (solenoidal_congr ha sol)
    (boundary_congr (fun x hx => (ha x hx).1) pos) (h.1.mp he) (h.2.1.mp hn) ((h.2.2 k).mp ez)
  intro x hx
  exact (ha x hx).2.eq_of_nhds.symm.trans (hv x hx)

/-- The closed unit ball in a Euclidean space of dimension at least three, with a
variable metric and a tensor smooth on an arbitrary open neighborhood. -/
theorem tensor_tomographyN (e : OrthonormalBasis ι ℝ E)
    (dim : 3 ≤ Module.finrank ℝ E)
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
  local_injectiveN e dim ho hu hσ hinv hf hs sol pos (local_flow ho hu hσ hinv) he hn hz

end
end OnePatch.Physical.Geometry.Contour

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

variable {A F : E → E →L[ℝ] E →L[ℝ] ℝ}

/-- Solenoidal injectivity for symmetric two-tensors in every dimension
at least three. Both A and F are supplied in the original coordinates.
The only geodesic data are the integrals on boundary-to-boundary chords. -/
theorem I₂_injective_of_dim_ge_three (dim : 3 ≤ Module.finrank ℝ E)
    (ho : IsOpen U) (hu : closedBall (0:E) 1 ⊆ U)
    (hA : SimpleMetric A U)
    (hf : ContDiffOn ℝ ∞ F U) (hs : ∀ x ∈ U, ∀ v w, F x v w = F x w v)
    (sol : solenoidal A U F)
    (hz : ∀ z T, BoundaryChord A U z T → I₂ A U F z T = 0) :
    ∀ x ∈ closedBall (0:E) 1, F x = 0 := by
  have hz' := boundary_data ho hu hA.toSmoothMetric hz
  obtain ⟨ht,hi,_⟩ := metricFrame_spec hA.toSmoothMetric
  have sym : ∀ x ∈ U, ∀ v w, pair (inFrame (metricFrame A U) F x) v w =
      pair (inFrame (metricFrame A U) F x) w v := by
    intro x hx v w
    rw [inFrame_pair,inFrame_pair,hs x hx]
  have h := tensor_tomographyN (stdOrthonormalBasis ℝ E) dim ho hu ht hi
    (inFrame_smooth ht hf) sym sol hA.strict hA.escape hA.regular hz'
  exact fun x hx => inFrame_zero (hi x (hu hx)) (h x hx)

end
end OnePatch.Physical.Geometry.Contour
