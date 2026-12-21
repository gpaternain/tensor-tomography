import KBStep
import KBSource

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry

open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6500

namespace BoundaryJet
open OnePatch.Projection OnePatch.Ray

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {k : ℕ} {Q : Type} {u : E × Vel E → ℝ} {f : E → E [×(k+1)]→L[ℝ] ℝ}
    {γ : Ray.Family E Q} {g : RankTwo.Frame E} {O : Set E}

/-- Zero ray integrals imply flatness of the sampled remainder along the
whole boundary in the base and velocity variables jointly. -/
theorem tensor_flat [FiniteDimensional ℝ E] (P : TensorPrimitive k u) (s : Sampler E k)
    (hg : Geodesic γ g) (cover : Covers γ O) (ho : IsOpen O)
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hp : Ray.Primitive γ (Ray.eval f) u) (hz : ray γ (Ray.eval f) = 0)
    (bd : Hypersurface O g) (rim_bd : rim O ⊆ γ.bd) :
    ∀ j, ∀ x ∈ rim O, ∀ w : E, w ≠ 0 →
      iteratedFDeriv ℝ j (P.normalize s).U (x,w) = 0 := by
  have van := Ray.boundary hp P.continuous hz
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      intro x hx w hw
      have hb : (fun v => u (x,v)) = 0 := funext (van x (rim_bd hx))
      have hp₀ : ∀ v : Vel E, remainder s u (x,v) = 0 := by
        intro v
        change u (x,v) - s.proj (fun v => u (x,v)) v = 0
        rw [hb,van x (rim_bd hx)]
        have hproj : s.proj (0 : Vel E → ℝ) = 0 := by
          change traceMap E k (s.lift 0) = 0
          rw [map_zero,map_zero]
        rw [hproj]
        exact sub_zero _
      ext m
      have h0 := tensor_radial (P.normalize s) x 0 0 w hw (fun v => by
        rw [iteratedFDeriv_zero_apply,(P.normalize s).unit,hp₀])
      rw [iteratedFDeriv_zero_apply] at h0 ⊢
      exact h0
    | succ n =>
      exact tensor_flat_step P s hσ hΓ bd n (fun i hi => ih i (Nat.lt_succ_of_le hi))
        (fun _ hx => tensor_source P s hg cover ho hσ hΓ hc hp hx.1 n)

end BoundaryJet

end
end OnePatch.Physical.Geometry.Contour
