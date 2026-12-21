import SNCoordinates
import SNTransverse

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology MeasureTheory Boxes
open OnePatch.Geometry OnePatch.Elimination OnePatch.Boundary OnePatch.Projection OnePatch.Ray
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 9000


variable {E V G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Set E} {g : RankTwo.Frame E} {κ : E × Vel E → G}
    {p q : G} {a : Atlas.Patch G H p} {c : VelocityChart E V}

namespace RayCoordinates
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (S : RayCoordinates K g c κ a q)

theorem charts (t : ℝ) (ht : t ∈ Ioo S.start S.stop) :
    ∃ C : FlowAt S.transport (a.coord ∘ κ ∘ c.lift) S.path t, C.time = S.time ∧
      ∀ᶠ y in 𝓝 (S.time (S.path t),a.coord (κ (c.lift (S.path t)))),
        ContDiffAt ℝ ∞ C.lift y ∧ (S.time (C.lift y),a.coord (κ (c.lift (C.lift y)))) = y :=
  exists_flow_at S.transport S.time (S.smooth t ht) (S.invertible t ht) (S.straight t ht) (S.vel ht)

include S in
theorem segment (hdim : Module.finrank ℝ E = 1 + Module.finrank ℝ V)
    (hH : Module.finrank ℝ H = Module.finrank ℝ V + Module.finrank ℝ V) :
    ∃ T : GeodesicSegment K c 0 κ a q, T.transport.g = g := by
  classical
  choose C ht hr using S.charts
  let k := a.coord ∘ κ ∘ c.lift
  have shots (t : ℝ) (h : t ∈ Ioo S.start S.stop) (u : ℝ) (h' : u ∈ Ioo S.start S.stop)
      (hne : t ≠ u) :
      Nonempty (Shooting (C t h).toTimeChart (C u h').toTimeChart (u-t)) := by
    have heq : k (S.path t) = k (S.path u) := congrArg a.coord
      ((S.chord t (Ioo_subset_Icc_self h)).trans (S.chord u (Ioo_subset_Icc_self h')).symm)
    refine TimeChart.shooting_of_transverse _ _ heq ?_ (sub_ne_zero.mpr hne.symm) hdim
      ?_ ?_ ?_ (S.transverse t h u h' hne)
    · rw [ht t h,ht u h']
      exact S.elapsed h h'
    · rw [ht t h]
      exact (S.smooth t h).self_of_nhds
    · rw [ht u h']
      exact (hr u h').self_of_nhds.1
    · rw [ht u h']
      exact (hr u h').mono fun _ hy => hy.2
  exact ⟨{
    start := S.start
    stop := S.stop
    path := S.path
    transport := S.transport
    cover := S.cover
    enters := S.enters
    leaves := S.leaves
    velocity := S.velocity
    chord := S.chord
    smooth := fun t h => (S.smooth t h).mono fun _ hy => hy.snd
    cont := S.cont
    dim := hH
    charts := C
    shooting := fun t h u h' hne => Classical.choice (shots t h u h' hne)
  },rfl⟩

end RayCoordinates

end
end OnePatch.Physical.Geometry.Contour
