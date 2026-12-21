import IAChart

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

theorem read_velocity {u : E × E} (hu : ‖u.2‖ = 1) (hs : ρ (φ (s,u)).1 < 0)
    (hn : (φ (s,u)).2 ≠ p.val) :
    HasDerivAt (fun r => readPhase p (φ (r,u))) (motion p g (readPhase p (φ (s,u)))) s := by
  have hv := (h.speed s u).trans hu
  rw [motion,phase_read p hv hn]
  exact ((read_smooth p hv hn).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
    (h.ode s u hs hu)

theorem advance (hz : ρ z.1 < 0)
    (hs : s ∈ Ioo (times φ ρ (phase p z)).1 (times φ ρ (phase p z)).2)
    (hn : (φ (s,phase p z)).2 ≠ p.val) :
    marked φ ρ R p d (readPhase p (φ (s,phase p z))) =
      (clock φ ρ p z + s,localRay φ ρ R p d z) := by
  have hu : ‖(phase p z).2‖ = 1 := (anglesTo p z.2).property
  have hv := (h.speed s _).trans hu
  have ht := h.time (phase p z) hz hu
  have hx : ρ (readPhase p (φ (s,phase p z))).1 < 0 := ht.span.2.2.2.2 s hs
  refine Prod.ext ?_ (congrArg (rayAtlas d).coord (rayPair_injective ?_))
  · change clock _ _ _ _ = clock _ _ _ _ + _
    rw [clock,phase_read p hv hn,ht.shift s hs,clock]
    simp only
    ring
  · rw [h.key_pair p hx,h.key_pair p hz,phase_read p hv hn,ht.constant s hs]

theorem straight (hz : Good φ ρ R p d z) :
    fderiv ℝ (marked φ ρ R p d) z (motion p g z) = (1,0) := by
  let u := phase p z
  let c := fun r => readPhase p (φ (r,u))
  have hv : ‖u.2‖ = 1 := (anglesTo p z.2).property
  have hn : (φ (0,u)).2 ≠ p.val := by rw [h.init]; exact angles_avoid p z.2
  have he : c 0 = z := by unfold c; rw [h.init]; exact read_phase _ _
  have hc : HasDerivAt c (motion p g z) 0 := by
    have hh : HasDerivAt c (motion p g (c 0)) 0 :=
      h.read_velocity hv (by rw [h.init]; exact hz.1) hn
    rwa [he] at hh
  have hd := ((h.regular hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc he.symm
  have hb : HasDerivAt (fun r : ℝ => (clock φ ρ p z + r,localRay φ ρ R p d z)) (1,0) 0 :=
    ((hasDerivAt_id' (0:ℝ)).const_add _).prodMk (hasDerivAt_const _ _)
  refine hd.unique (hb.congr_of_eventuallyEq ?_)
  have ct : Continuous (fun r => (φ (r,u)).2) :=
    h.smooth.continuous.snd.comp (continuous_id.prodMk continuous_const)
  have ht := (h.time u hz.1 hv).span
  filter_upwards [Ioo_mem_nhds ht.1 ht.2.1,ct.continuousAt.eventually_ne hn] with r hr hr'
  exact h.advance hz.1 hr hr'

end Surround

end
end OnePatch.Physical.Geometry.Contour
