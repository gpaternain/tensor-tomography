import IALabel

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

def clock (φ : ℝ × (E × E) → E × E) (ρ : E → ℝ) (p : Vel E) (z : E × Angles) : ℝ :=
  -(times φ ρ (phase p z)).1

def rayKey (φ : ℝ × (E × E) → E × E) (ρ : E → ℝ) (R : ℝ) (q₀ : Vel E × Vel E)
    (p : Vel E) := rayLabel φ ρ R q₀ ∘ (angularChart p).lift

def localRay (φ : ℝ × (E × E) → E × E) (ρ : E → ℝ) (R : ℝ) (p : Vel E)
    (d : RaySpace q₀) := (rayAtlas d).coord ∘ rayKey φ ρ R q₀ p

def marked (φ : ℝ × (E × E) → E × E) (ρ : E → ℝ) (R : ℝ) (p : Vel E)
    (d : RaySpace q₀) (z : E × Angles) := (clock φ ρ p z, localRay φ ρ R p d z)

def Good (φ : ℝ × (E × E) → E × E) (ρ : E → ℝ) (R : ℝ) (p : Vel E)
    (d : RaySpace q₀) (z : E × Angles) : Prop :=
  ρ z.1 < 0 ∧ (rayAtlas d).block ∈ 𝓝 (rayKey φ ρ R q₀ p z)

namespace Surround
variable (h : Surround g φ ρ R q₀)
include h

theorem key_cont (p : Vel E) (hz : ρ z.1 < 0) :
    ContinuousAt (rayKey φ ρ R q₀ p) z := by
  have hc : Continuous (fun u => anglesTo p u) :=
    ((angles_analytic p).continuous).subtype_mk _
  have hl : Continuous (angularChart p).lift := continuous_fst.prodMk (hc.comp continuous_snd)
  exact (h.cont (z := (angularChart p).lift z) hz).comp (f := (angularChart p).lift) hl.continuousAt

theorem near (hz : Good φ ρ R p d z) : ∀ᶠ y in 𝓝 z, Good φ ρ R p d y := by
  filter_upwards [(h.continuous.comp (continuous_fst (Y := Angles))).continuousAt.eventually
    (gt_mem_nhds hz.1), (h.key_cont p hz.1).eventually (eventually_eventually_nhds.mpr hz.2)] with y hy hy'
  exact ⟨hy,hy'⟩

theorem key_pair (p : Vel E) (hz : ρ z.1 < 0) :
    rayPair (rayKey φ ρ R q₀ p z) = encodeRay R (entry φ ρ (phase p z)) :=
  h.pair (z := (angularChart p).lift z) hz

theorem regular (hz : Good φ ρ R p d z) :
    ContDiffAt ℝ ∞ (marked φ ρ R p d) z := by
  have ht := h.time (phase p z) hz.1 (anglesTo p z.2).property
  have hc : ContDiffAt ℝ ∞ (clock φ ρ p) z :=
    (ht.smooth.comp z (phase_smooth p).contDiffAt).fst.neg
  have he : ContDiff ℝ ∞ (encodeRay (E := E) R) :=
    (contDiff_const.smul contDiff_fst).prodMk contDiff_snd
  have ha := he.contDiffAt.comp z (ht.enter.comp z (phase_smooth p).contDiffAt)
  have hh : ContDiffAt ℝ ∞ (rayRead d) (rayPair (rayKey φ ρ R q₀ p z)) :=
    rayRead_smooth _ _ (mem_of_mem_nhds hz.2)
  rw [h.key_pair p hz.1] at hh
  refine hc.prodMk ((hh.comp z ha).congr_of_eventuallyEq ?_)
  filter_upwards [h.near hz] with y hy
  exact congrArg (rayRead d) (h.key_pair p hy.1)

end Surround

end
end OnePatch.Physical.Geometry.Contour
