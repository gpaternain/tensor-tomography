import Available
import Solenoidal

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology MeasureTheory Boxes
open OnePatch.Geometry OnePatch.Elimination OnePatch.Boundary OnePatch.Projection OnePatch.Ray
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000

variable {E V W Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure (Coord Z)) [μ.IsAddHaarMeasure] (ν : Measure Z) [ν.IsAddHaarMeasure]
    (m : Measure (Site Z)) [m.IsAddHaarMeasure]

/-- Input for changing velocity charts at a contact. The same change
transports every linear form. The real germ is specified before the
parameters of the estimate. -/
structure Representation (w : E × V → ℝ) (ev : V → W →ₗ[ℝ] ℝ) (p : E × V)
    (a : E → W) where
  F : Space Z → ℝ × Z → ℂ
  χ : E → Space Z
  v : E × V → Velocity Z
  pull : E → (Velocity Z →L[ℝ] ℝ) →L[ℝ] W
  smooth : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ χ x
  smoothPull : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ pull x
  direction : Tendsto (fun x => (χ x.1, (v x).1⁻¹ • (v x).2)) (𝓝 p)
    (𝓝 ((0 : Space Z),(0 : ℝ × Z)))
  nonzero : ∀ᶠ x in 𝓝 p, (v x).1 ≠ 0
  action : ∀ᶠ x in 𝓝 p, ∀ b : Velocity Z →L[ℝ] ℝ, ev x.2 (pull x.1 b) = b (v x)
  equality : ∀ᶠ x in 𝓝 p, w x - ev x.2 (a x.1) =
    (Laurent.extend 2 (F (χ x.1)) (v x).1 (v x).2).re
  data : Available μ ν F

omit [NormedSpace ℝ V] in
include m in
theorem regular_of_representation [FiniteDimensional ℝ E]
    {w : E × V → ℝ} {ev : V → W →ₗ[ℝ] ℝ} {p : E × V}
    {P : Set (E × V → ℝ)} {a : E → W}
    (includeFields : ∀ b : E → W, ContDiff ℝ ∞ b → (fun x => ev x.2 (b x.1)) ∈ P)
    (ha : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ a x)
    (r : Representation μ ν w ev p a) : Regular P w p := by
  obtain ⟨b,hb,he⟩ := rank_two μ ν m r.data
  have hs : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞
      (fun y => a y + r.pull y (b (r.χ y))) x := by
    filter_upwards [ha,r.smooth,r.smoothPull] with x hx hd hp
    exact hx.add (hp.clm_apply (hb.contDiffAt.comp x hd))
  obtain ⟨g,hg,heq⟩ := smooth_germ hs
  refine ⟨_,includeFields g hg,?_⟩
  filter_upwards [(continuous_fst.tendsto p).eventually heq,r.nonzero,r.action,
    r.equality,r.direction.eventually he] with x h hn hu hv hi
  rw [← show a x.1 + r.pull x.1 (b (r.χ x.1)) = g x.1 from h,map_add,hu,
    ← hi (r.v x).1 (r.v x).2 hn rfl]
  exact (sub_eq_iff_eq_add'.mp hv)

end
end OnePatch.Physical.Geometry.Contour
