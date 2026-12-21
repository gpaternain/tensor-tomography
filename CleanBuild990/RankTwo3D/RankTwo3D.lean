import KSolenoidal
import KConverse

/-! Extra compilation test for the original problem in dimension three.
This file is separate from the 990 modules in the release archive. -/
open OnePatch.Physical.Geometry.Contour Metric OnePatch OnePatch.RankTwo
open scoped ContDiff
local notation "E" => EuclideanSpace ℝ (Fin 3)
namespace CleanBuildReview
variable {U : Set E} {A : E → E →L[ℝ] E →L[ℝ] ℝ}
    (ho : IsOpen U) (hu : closedBall (0:E) 1 ⊆ U) (hA : SimpleMetric A U)
    (f : E → E [×2]→L[ℝ] ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (hs : ∀ x ∈ ball (0:E) 1, Polarization.Symmetric (f x))
include ho hu hA hf hs

theorem rankTwoKernel :
    (∀ z t, BoundaryChord A U z t →
       let γ := fun r => (metricFlow A U (r,z)).1
       (∫ r in (0:ℝ)..t, f (γ r) (fun _ => deriv γ r)) = 0) ↔
    ∃ a : E → E [×1]→L[ℝ] ℝ, (∀ x, Polarization.Symmetric (a x)) ∧ ContDiff ℝ ∞ a ∧
      (∀ x ∈ sphere (0:E) 1, a x = 0) ∧
      Set.EqOn (tensorInFrame (metricFrame A U) f)
        (Covariant.ds (leviFrame (metricFrame A U)) a) (ball (0:E) 1) :=
  Iₘ_kernel_of_dim_ge_three (k := 1) (by simp) ho hu hA hf hs

theorem rankTwoSolenoidal (hsol : tensorSolenoidal A U f)
    (hz : ∀ z t, BoundaryChord A U z t →
       let γ := fun r => (metricFlow A U (r,z)).1
       (∫ r in (0:ℝ)..t, f (γ r) (fun _ => deriv γ r)) = 0) :
    ∀ x ∈ closedBall (0:E) 1, f x = 0 :=
  Iₘ_injective_of_dim_ge_three (k := 1) (by simp) ho hu hA hf hs hsol hz

#check rankTwoKernel
#check rankTwoSolenoidal
#print axioms rankTwoKernel
#print axioms rankTwoSolenoidal
end CleanBuildReview
