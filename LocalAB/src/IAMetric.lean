import IALocal
import IATensor
import IVMetric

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

/-- Smooth positive definite symmetric metric in the ball chart. -/
structure SmoothMetric (A : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) : Prop where
  smooth : ContDiffOn ℝ ∞ A U
  symmetric : ∀ x ∈ U, ∀ v w, A x v w = A x w v
  positive : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < A x v v

/-- Choose a smooth orthonormal frame. All the analytic conclusions apply to
any such choice by the frame version of the theorem. -/
def metricFrame (A : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) : E → E →L[ℝ] E :=
  Classical.epsilon (fun σ : E → E →L[ℝ] E =>
    ContDiffOn ℝ ∞ σ U ∧ (∀ x ∈ U, (σ x).IsInvertible) ∧
      ∀ x ∈ U, ∀ v w, A x (σ x v) (σ x w) = ⟪v,w⟫)

theorem metricFrame_spec (hA : SmoothMetric A U) :
    ContDiffOn ℝ ∞ (metricFrame A U) U ∧ (∀ x ∈ U, (metricFrame A U x).IsInvertible) ∧
      ∀ x ∈ U, ∀ v w, A x (metricFrame A U x v) (metricFrame A U x w) = ⟪v,w⟫ :=
  Classical.epsilon_spec (gram_frame hA.smooth hA.symmetric hA.positive)

def metricFlow (A : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) :=
  flow (leviFrame (metricFrame A U))

theorem metricFlow_spec (ho : IsOpen U) (hu : closedBall (0:E) 1 ⊆ U)
    (hA : SmoothMetric A U) :
    GlobalFlow (leviFrame (metricFrame A U)) (metricFlow A U) :=
  local_flow ho hu (metricFrame_spec hA).1 (metricFrame_spec hA).2.1

/-- The three geometric hypotheses for the original closed ball. -/
structure SimpleMetric (A : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) : Prop extends SmoothMetric A U where
  strict : ∀ z : E × E, z.1 ∈ sphere (0:E) 1 → ‖z.2‖ = 1 →
    along (leviFrame (metricFrame A U)) ballFunction z = 0 →
    0 < fderiv ℝ (along (leviFrame (metricFrame A U)) ballFunction) z
      (geodesicField (leviFrame (metricFrame A U)) z)
  escape : Escapes (metricFlow A U)
  regular : ClosedNoConjugate (metricFlow A U)

def solenoidal (A : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E)
    (F : E → E →L[ℝ] E →L[ℝ] ℝ) : Prop :=
  CovariantSolenoidal (stdOrthonormalBasis ℝ E) (leviFrame (metricFrame A U))
    (inFrame (metricFrame A U) F) (ball (0:E) 1)

def zeroIntegrals (A : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E)
    (F : E → E →L[ℝ] E →L[ℝ] ℝ) : Prop :=
  ZeroData (metricFlow A U) (inFrame (metricFrame A U) F)

/-- Solenoidal injectivity of the geodesic ray transform of smooth
symmetric two-tensors on a simple three-dimensional ball. Both A and F
are ordinary bilinear forms in the original base coordinates. -/
theorem solenoidal_injectivity (dim : Module.finrank ℝ E = 3)
    (ho : IsOpen U) (hu : closedBall (0:E) 1 ⊆ U)
    (hA : SimpleMetric A U)
    (hf : ContDiffOn ℝ ∞ F U) (hs : ∀ x ∈ U, ∀ v w, F x v w = F x w v)
    (sol : solenoidal A U F) (hz : zeroIntegrals A U F) :
    ∀ x ∈ closedBall (0:E) 1, F x = 0 := by
  obtain ⟨ht,hi,_⟩ := metricFrame_spec hA.toSmoothMetric
  have sym : ∀ x ∈ U, ∀ v w, pair (inFrame (metricFrame A U) F x) v w =
      pair (inFrame (metricFrame A U) F x) w v := by
    intro x hx v w
    rw [inFrame_pair,inFrame_pair,hs x hx]
  have h := tensor_tomography (stdOrthonormalBasis ℝ E) dim ho hu ht hi
    (inFrame_smooth ht hf) sym sol hA.strict hA.escape hA.regular hz
  exact fun x hx => inFrame_zero (hi x (hu hx)) (h x hx)

end
end OnePatch.Physical.Geometry.Contour
