import BRExp

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology MeasureTheory Boxes
open OnePatch.Geometry OnePatch.Elimination OnePatch.Boundary OnePatch.Projection OnePatch.Ray
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 9000


variable {E V G H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Set E} {g : RankTwo.Frame E} {κ : E × Vel E → G}
    {p q : G} {a : Atlas.Patch G H p} {c : VelocityChart E V}

/-- Data of the forward ray labels and exponential map in a frame.
No comparison of angular images at distinct times is assumed. -/
structure ExponentialCoordinates (K : Set E) (g : RankTwo.Frame E) (c : VelocityChart E V)
    (κ : E × Vel E → G) {p : G} (a : Atlas.Patch G H p) (q : G) where
  start : ℝ
  stop : ℝ
  path : ℝ → E × V
  X : E × V → E × V
  time : E × V → ℝ
  base : ∀ z, (X z).1 = g.σ z.1 (c.θ z.2).val
  turn : ∀ z, fderiv ℝ (fun v => (c.θ v).val) z.2 (X z).2 =
    -(g.Γ z.1 (c.θ z.2).val (c.θ z.2).val)
  cover : ∀ z ∈ K ×ˢ (univ : Set (Vel E)), κ z = q →
    ∃ t ∈ Icc start stop, c.lift (path t) = z
  enters : (path start).1 ∉ K
  leaves : (path stop).1 ∉ K
  velocity : ∀ t ∈ Icc start stop, HasDerivAt path (X (path t)) t
  chord : ∀ t ∈ Icc start stop, κ (c.lift (path t)) = q
  cont : ∀ t ∈ Ioo start stop, ContinuousAt (κ ∘ c.lift) (path t)
  smooth : ∀ t ∈ Ioo start stop, ∀ᶠ z in 𝓝 (path t),
    ContDiffAt ℝ ∞ (fun z => (time z,a.coord (κ (c.lift z)))) z
  invertible : ∀ t ∈ Ioo start stop,
    (fderiv ℝ (fun z => (time z,a.coord (κ (c.lift z)))) (path t)).IsInvertible
  straight : ∀ t ∈ Ioo start stop, ∀ᶠ z in 𝓝 (path t),
    fderiv ℝ (fun z => (time z,a.coord (κ (c.lift z)))) z (X z) = (1,0)
  immersion : ∀ v, Function.Injective (fderiv ℝ (fun u => (c.θ u).val) v)
  exponential : ∀ t ∈ Ioo start stop, ∀ u ∈ Ioo start stop, t ≠ u →
    ExponentialAt (fun v => (c.θ v).val) time (a.coord ∘ κ ∘ c.lift)
      (path t) (path u) (u-t)

/-- Nonsingularity of the exponential differential gives the angular
transversality used in the exclusion argument. -/
def ExponentialCoordinates.toRay (s : ExponentialCoordinates K g c κ a q) :
    RayCoordinates K g c κ a q where
  start := s.start
  stop := s.stop
  path := s.path
  X := s.X
  time := s.time
  base := s.base
  turn := s.turn
  cover := s.cover
  enters := s.enters
  leaves := s.leaves
  velocity := s.velocity
  chord := s.chord
  cont := s.cont
  smooth := s.smooth
  invertible := s.invertible
  straight := s.straight
  transverse := by
    intro t ht u hu hne
    exact transverse_of_exp (fun v => (c.θ v).property)
      (c.analytic _ (mem_univ _)).differentiableAt (s.immersion _)
      (sub_ne_zero.mpr hne.symm)
      ((s.smooth t ht).self_of_nhds.differentiableAt (by simp))
      ((s.smooth u hu).self_of_nhds.differentiableAt (by simp))
      (s.invertible u hu) (s.exponential t ht u hu hne)

end
end OnePatch.Physical.Geometry.Contour
