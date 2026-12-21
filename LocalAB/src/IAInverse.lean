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

theorem restore (hz : Good φ ρ R p d z) :
    φ ((marked φ ρ R p d z).1,decodeRay R (rayWrite d (marked φ ρ R p d z).2)) = phase p z := by
  change φ (clock φ ρ p z,decodeRay R (rayWrite d ((rayAtlas d).coord (rayKey φ ρ R q₀ p z)))) = _
  rw [show rayWrite d ((rayAtlas d).coord (rayKey φ ρ R q₀ p z)) =
    rayPair (rayKey φ ρ R q₀ p z) from rayWrite_read d _ (mem_of_mem_nhds hz.2)]
  have he : decodeRay R (rayPair (rayKey φ ρ R q₀ p z)) = entry φ ρ (phase p z) :=
    h.decode (z := (angularChart p).lift z) hz.1
  rw [he,clock,entry,h.law,add_neg_cancel,h.init]

theorem nonsingular [FiniteDimensional ℝ E] (hz : Good φ ρ R p d z) :
    (fderiv ℝ (marked φ ρ R p d) z).IsInvertible := by
  let A := marked φ ρ R p d
  let B := fun y : ℝ × Four => φ (y.1,decodeRay R (rayWrite d y.2))
  have hd : ContDiff ℝ ∞ (decodeRay (E := E) R) :=
    (contDiff_const.smul contDiff_fst).prodMk contDiff_snd
  have hb : ContDiff ℝ ∞ B :=
    h.smooth.comp (contDiff_fst.prodMk (hd.comp ((rayWrite_smooth d).comp contDiff_snd)))
  have he : ∀ᶠ y in 𝓝 z, (readPhase p ∘ B) (A y) = y := by
    filter_upwards [h.near hz] with y hy
    exact (congrArg (readPhase p) (h.restore hy)).trans (read_phase p y)
  have hr : ContDiffAt ℝ ∞ (readPhase p) (B (A z)) := by
    rw [show B (A z) = phase p z from h.restore hz]
    exact read_smooth _ (anglesTo p z.2).property (angles_avoid p z.2)
  have hi := injective_differential ((h.regular hz).differentiableAt (by simp))
    ((hr.comp (A z) hb.contDiffAt).differentiableAt (by simp)) he
  have hm : Module.finrank ℝ (E × Angles) = Module.finrank ℝ (ℝ × Four) := by
    simp [Module.finrank_prod,Angles,Four,Fact.out (p := Module.finrank ℝ E = 2 + 1)]
  let L := (fderiv ℝ A z).toLinearMap
  let e := L.linearEquivOfInjective hi hm
  exact ⟨e.toContinuousLinearEquiv,rfl⟩

end Surround

end
end OnePatch.Physical.Geometry.Contour
