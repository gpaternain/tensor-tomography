import IADynamics
import IVExp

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

theorem shoot (d : RaySpace q₀) (hz : ρ z.1 < 0) (hs : 0 < s)
    (hb : s < (times φ ρ (phase p z)).2)
    (hn : (φ (s,phase p z)).2 ≠ p.val) :
    ExponentialAt (fun v => (anglesTo p v).val) (clock φ ρ p) (localRay φ ρ R p d)
      z (readPhase p (φ (s,phase p z))) s := by
  let u := phase p z
  let a := (s,z.2)
  let j := fun y : ℝ × Angles => (z.1,y.2)
  let S := fun y : ℝ × Angles => φ (y.1,phase p (j y))
  have hi : ContDiff ℝ ∞ j := contDiff_const.prodMk contDiff_snd
  have ht := h.time u hz (anglesTo p z.2).property
  have hv : ‖u.2‖ = 1 := (anglesTo p z.2).property
  have hw : ‖(S a).2‖ = 1 := (h.speed s u).trans hv
  have hc : ContDiff ℝ ∞ S := h.smooth.comp (contDiff_fst.prodMk ((phase_smooth p).comp hi))
  refine ⟨readPhase p ∘ S, expFlow φ z.1,rfl,?_,?_,?_,?_⟩
  · exact ((read_smooth p hw hn).comp a hc.contDiffAt).differentiableAt (by simp)
  · have hu : u.2 ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
    exact (expFlow_nonzero_smooth h.toUnitEvolution z.1 _ (smul_ne_zero hs.ne' hu)).differentiableAt (by simp)
  · refine h.nc u hz hv s hs ?_
    intro t hh
    exact ht.span.2.2.2.2 _ ⟨ht.span.1.trans_le hh.1,lt_of_le_of_lt hh.2 hb⟩
  · have hc' : ContinuousAt (fun y => times φ ρ (phase p (j y))) a :=
      by
        have hh : ContDiffAt ℝ ∞ (times φ ρ) ((phase p ∘ j) a) := ht.smooth
        exact (hh.comp a ((phase_smooth p).comp hi).contDiffAt).continuousAt
    have hs' : ContinuousAt (fun y : ℝ × Angles => y.1) a := continuous_fst.continuousAt
    filter_upwards [hs'.eventually (lt_mem_nhds hs),
      (hc'.snd.sub hs').eventually (lt_mem_nhds (sub_pos.mpr hb)),
      hc.continuous.snd.continuousAt.eventually_ne (show (S a).2 ≠ p.val from hn)] with y hy hy' hn'
    have ht' := h.time (phase p (j y)) hz (anglesTo p y.2).property
    refine ⟨h.advance (z := j y) hz ⟨ht'.span.1.trans hy,sub_pos.mp hy'⟩ hn',?_⟩
    change (S y).1 = expFlow φ _ _
    rw [expFlow,norm_smul,Real.norm_of_nonneg (show 0 < y.1 from hy).le,
      (anglesTo p y.2).property,mul_one,inv_smul_smul₀ (ne_of_gt hy)]
    rfl

end Surround

end
end OnePatch.Physical.Geometry.Contour
