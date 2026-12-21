import IAInverse
import IAShoot

namespace OnePatch.Physical.Geometry.Contour

open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Metric Glancing RayBall
variable [Fact (Module.finrank ℝ E = 2 + 1)] {p : Vel E} {g : Frame E}
    {φ : ℝ × (E × E) → E × E} {ρ : E → ℝ} {R : ℝ}

variable {q₀ : Vel E × Vel E} {d : RaySpace q₀} {z : E × Angles} {s : ℝ}

namespace Surround
variable (h : Surround g φ ρ R q₀)
include h

theorem transverse [FiniteDimensional ℝ E] {x : E × E} {t u : ℝ}
    (hx : ρ x.1 < 0) (hv : ‖x.2‖ = 1) (hn : ∀ r, (φ (r,x)).2 ≠ p.val)
    (ht : t ∈ Ioo (times φ ρ x).1 (times φ ρ x).2)
    (hu : u ∈ Ioo (times φ ρ x).1 (times φ ρ x).2)
    (gt : Good φ ρ R p d (readPhase p (φ (t,x))))
    (gu : Good φ ρ R p d (readPhase p (φ (u,x))))
    (htu : t < u) :
    Transverse (fderiv ℝ (localRay φ ρ R p d) (readPhase p (φ (t,x))))
      (fderiv ℝ (localRay φ ρ R p d) (readPhase p (φ (u,x)))) := by
  let a := readPhase p (φ (t,x))
  have he : phase p a = φ (t,x) := phase_read p ((h.speed t x).trans hv) (hn t)
  have hs : φ (u-t,phase p a) = φ (u,x) := by rw [he,h.law,add_sub_cancel]
  have hd : u-t < (times φ ρ (phase p a)).2 := by
    rw [he,(h.time x hx hv).shift t ht]
    exact sub_lt_sub_right hu.2 _
  have hj := h.shoot (p := p) (z := a) d gt.1 (sub_pos.mpr htu) hd
    (by rw [hs]; exact hn u)
  rw [hs] at hj
  exact transverse_of_exp (fun v => (anglesTo p v).property)
    ((angles_analytic p).differentiable (by simp) a.2)
    (phase_immersion p a.2) (sub_pos.mpr htu).ne'
    ((h.regular gt).differentiableAt (by simp)) ((h.regular gu).differentiableAt (by simp))
    (h.nonsingular gu) hj

end Surround

end
end OnePatch.Physical.Geometry.Contour
