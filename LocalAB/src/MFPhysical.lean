import MWGerm
import MRWeight
import MPYPlateau
import MPXNormal

/-! Physical slope analyticity on a genuine product patch.
The extension is one L²-valued map on a common complex ball. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Real OnePatch.Packets
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6500
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
variable {Ψ : ℝ → Type*} {C : Coefficients E Ψ}
    {U : (Family E Ψ)ˣ} {P F χ D : Family E Ψ}

open OnePatch.Midpoint OnePatch.Physical.Geometry.Contour Metric
variable {p : ℕ} [Measure.IsAddHaarMeasure (volume : Measure (ℝ × E))]

/-- The extension agrees with the actual inverse Fourier representative on the
base ball. The equality on the base is an L² equality at each real slope. -/
def PhysicalGerm (b : OrthonormalBasis (Fin p) ℝ E) (u : Test E) (r : ℝ) : Prop :=
  ∃ (V : (Fin p → ℂ) → Lp ℂ 2 (volume : Measure (ℝ × E))) (δ : ℝ),
    0 < δ ∧ DifferentiableOn ℂ V (ball 0 δ) ∧
    ∀ᶠ x : Fin p → ℝ in 𝓝 0, (fun y => V (realAngles x) y) =ᵐ[volume]
      (ball (0 : ℝ × E) r).indicator (fun y => physical u y (slopeFrame b x))

theorem physical_error_germ (b : OrthonormalBasis (Fin p) ℝ E) (u : Test E)
    {d τ A r J : ℝ} (hd : 0 < d) (ht : 0 < τ) (hr : 0 < r)
    (h : ∀ᶠ n : ℕ in atTop, ∃ w : Setting Ψ, w.N = n ∧ w.A = A ∧
      (∀ v : Test E, ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r,
        physical (action w (U.val : Family E Ψ) v) y (slopeFrame b x) =
        physical v y (slopeFrame b x)) ∧
      ‖action w (U.val : Family E Ψ) (u - inverseApprox w d u)‖ ≤ J * exp (-τ*n)) :
    PhysicalGerm b u r := by
  obtain ⟨L,hL⟩ := exists_normalized_synthesis E
  have hm : MeasurableSet (ball (0 : ℝ × E) r) := measurableSet_ball
  have ht' : HolomorphicTrace (observed (slopeFrame b) ((baseCut volume hm).comp L) u) := by
    apply weighted_error_germ (U := U) (A := A) (J := J)
      (slopeFrame_cont b) (slopeFrame_lower b) (slopeFrame_measurePreserving b) u hd ht hr
    filter_upwards [h] with n hn
    obtain ⟨w,hw,hA,hs,hb⟩ := hn
    exact ⟨w,hw,hA,fun v x hx => observed_cut_congr _ _ b hL hm x (hs v x hx),hb⟩
  obtain ⟨V,δ,hδ,hhol,hreal⟩ := ht'
  refine ⟨V,δ,hδ,hhol,?_⟩
  filter_upwards [hreal] with x hx
  rw [hx]
  exact observed_cut_physical_ae u b (hL u) hm x

end
end OnePatch.Angular.Calculus.Realization
