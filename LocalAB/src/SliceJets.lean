import RealJets
import TracePullback
import CentralReal

namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter CoreNorm Concrete Recenter Laurent.Circle Metric Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] {a₀ c q T δ d B A M σ₀ K C₁ K₁ K₂ rank : ℝ}
    {U : Site V → ℝ →ᵇ ℂ}

def Restriction (k : Phase V → ℂ) (T : ℝ) (U : Site V → ℝ →ᵇ ℂ)
    (i : Index V a₀) (c : ℝ) : Prop :=
  ∀ x ∈ Q V (6*c), k (x,0) =
    integral T (U (spatial (place a₀ i.val x))) (place a₀ i.val x).2.2.2.2

theorem restriction_identity (ht : 0 < T) (e : ι → V) (hU : ContDiff ℝ ∞ U)
    (hs : HasCompactSupport U) (hz : ∀ x : Site V, x.1.1 < 0 → U x = 0)
    (δ : ℝ) (j : ℕ) (i : Index V a₀)
    {Y : Phase V} {Z : ι → Phase V} {k : Coef (Phase V)} {W₀ : Phase V → ℂ}
    (hy : Y = (((0,1,0,0,0) : Coord V),0))
    (hZ : ∀ b, Z b = (((0,0,e b,0,0) : Coord V),0))
    (hk : Restriction k.val T U i c)
    (hw : ∀ x ∈ Q V (6*c), W₀ (x,0) = (centralReal a₀ i.val x : ℂ)) :
    ∀ x ∈ Q V (6*c), ‖initial δ (R i)⁻¹ (L j i) Y Z k W₀ (x,0)‖^2 =
      massFn (signals ht e hU hs hz) δ j i x := by
  intro x hx
  have hi : ∀ᶠ p in 𝓝 x, k.val (p,0) =
      integral T (U (spatial (place a₀ i.val p))) (place a₀ i.val p).2.2.2.2 := by
    filter_upwards [isOpen_ball.mem_nhds hx] with p hp
    exact hk p hp
  have hd := diff_of_smooth (coeff_smooth k) (x,0)
  refine identify_real ht e hU hs hz δ j i x (hk x hx) ?_ ?_ (hw x hx)
  · rw [hy]
    exact pullback_y ht hU hd hi
  · intro b
    rw [hZ b]
    exact pullback_z ht hU hd hi e b

end
end OnePatch.Physical.Geometry.Contour
