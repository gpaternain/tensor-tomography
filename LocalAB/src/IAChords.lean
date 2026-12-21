import IAChart
import IAInterval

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

theorem constant {x : E × Vel E} (hx : ρ x.1 < 0)
    {t : ℝ} (ht : t ∈ Ioo (times φ ρ (x.1,x.2.val)).1 (times φ ρ (x.1,x.2.val)).2)
    (hn : (φ (t,x.1,x.2.val)).2 ≠ p.val) :
    rayKey φ ρ R q₀ p (readPhase p (φ (t,x.1,x.2.val))) = rayLabel φ ρ R q₀ x := by
  have hu := (h.speed t (x.1,x.2.val)).trans x.2.property
  have ht' := h.time (x.1,x.2.val) hx x.2.property
  have hr : ρ (readPhase p (φ (t,x.1,x.2.val))).1 < 0 := ht'.span.2.2.2.2 _ ht
  apply rayPair_injective
  rw [h.key_pair p hr,h.pair hx,phase_read p hu hn,ht'.constant t ht]

theorem cover {x y : E × Vel E} (hx : ρ x.1 < 0) (hy : ρ y.1 < 0)
    (he : rayLabel φ ρ R q₀ y = rayLabel φ ρ R q₀ x)
    (hn : ∀ t, (φ (t,x.1,x.2.val)).2 ≠ p.val) :
    ∃ t ∈ Ioo (times φ ρ (x.1,x.2.val)).1 (times φ ρ (x.1,x.2.val)).2,
      (angularChart p).lift (readPhase p (φ (t,x.1,x.2.val))) = y := by
  have hh : entry φ ρ (x.1,x.2.val) = entry φ ρ (y.1,y.2.val) := by
    rw [← h.decode (z := x) hx,← h.decode (z := y) hy,he]
  obtain ⟨t,ht,ht'⟩ := h.toUnitEvolution.meet hx x.2.property hy y.2.property hh
  have hu := (h.speed t (x.1,x.2.val)).trans x.2.property
  have hp := (phase_read p hu (hn t)).trans ht'
  exact ⟨t,ht,Prod.ext (congrArg (@Prod.fst E E) hp) (Subtype.ext (congrArg (@Prod.snd E E) hp))⟩

end Surround

end
end OnePatch.Physical.Geometry.Contour
