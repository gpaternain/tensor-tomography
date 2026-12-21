import JBack
import JJoint
import PMThree

/-! Joint regularity for the product measure and the physical slope frame. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Function Module Metric Real OnePatch.Physical.Geometry.Contour
open scoped ContDiff Topology FourierTransform RealInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6800
variable {p : ℕ} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

open OnePatch.Angular.Calculus.Realization

local instance : MeasurableSpace (WithLp 2 (ℝ × X)) := borel _
local instance : BorelSpace (WithLp 2 (ℝ × X)) := ⟨rfl⟩

theorem pair_joint {V : (Fin p → ℂ) → Lp ℂ 2 (volume : Measure (ℝ × X))}
    {r R : ℝ} {u : (ℝ × X) × (Fin p → ℝ) → ℂ} (hr : 0 < r) (hR : 0 < R)
    (hd : DifferentiableOn ℂ V (ball 0 R))
    (hu : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ u z)
    (hv : ∀ᶠ x : Fin p → ℝ in 𝓝 0, ∀ᵐ y ∂volume, y ∈ ball 0 r →
      V (realAngles x) y = u (y,x)) : Joint u := by
  obtain ⟨W,hw,s,hs,hW⟩ := pair_lift hr hd hv
  apply joint_back
  refine joint_of_lp hs hR hw ?_ hW
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ X
  let A := e.prod (ContinuousLinearEquiv.refl ℝ (Fin p → ℝ))
  have ht : Tendsto A (𝓝 0) (𝓝 0) := by simpa only [map_zero] using A.continuous.tendsto 0
  filter_upwards [ht.eventually hu] with z hz
  exact hz.comp z A.contDiff.contDiffAt

theorem slope_joint {r : ℝ} {u : (ℝ × X) × X → ℂ} {b : OrthonormalBasis (Fin p) ℝ X}
    (hr : 0 < r) (h : HolomorphicSlope b u r)
    (hu : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ u z) :
    Joint (fun z : (ℝ × X) × (Fin p → ℝ) => u (z.1,slopeFrame b z.2)) := by
  obtain ⟨V,R,hR,hV,hv⟩ := h
  let A := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p => ℝ)).symm
  have hb : ContDiff ℝ ∞ (slopeFrame b) :=
    b.repr.symm.toContinuousLinearEquiv.contDiff.comp A.contDiff
  let B : (ℝ × X) × (Fin p → ℝ) → (ℝ × X) × X := fun z => (z.1,slopeFrame b z.2)
  have hd : ContDiff ℝ ∞ B := contDiff_fst.prodMk (hb.comp contDiff_snd)
  have h0 : B 0 = 0 := by
    change ((0 : ℝ × X),b.repr.symm (0 : EuclideanSpace ℝ (Fin p))) = _
    rw [map_zero]
    rfl
  have ht : Tendsto B (𝓝 0) (𝓝 0) := by simpa only [h0] using hd.continuous.tendsto 0
  apply pair_joint (u := u ∘ B) hr hR hV
  · filter_upwards [ht.eventually hu] with z hz
    exact hz.comp z hd.contDiffAt
  filter_upwards [hv] with x hx
  filter_upwards [hx] with y hy
  intro hy'
  exact hy.trans (Set.indicator_of_mem hy' _)


end
end OnePatch.Midpoint
