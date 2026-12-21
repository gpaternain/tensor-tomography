import ChordAssembly

/-! The normalized primitive needs only fixed-velocity base smoothness
for the regular-germ argument. The stronger differentiability used by
the transport step is part of the frame law on each chart. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology OnePatch.Boundary OnePatch.Geometry OnePatch.RankTwo
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 120000

open OnePatch.Projection OnePatch.Ray

variable {E V G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : E × Vel E → ℝ} {K : Set E}

theorem normalized_smooth (s : Sampler E 1)
    (hs : ∀ v, ContDiff ℝ ∞ (fun x => u (x,v))) (v : Vel E) :
    ContDiff ℝ ∞ (fun x => remainder s u (x,v)) := by
  let a : E → E [×1]→L[ℝ] ℝ := fun x => s.coeff (fun w => u (x,w))
  have ha : ContDiff ℝ ∞ a :=
    contDiff_iff_contDiffAt.mpr fun _ => s.smooth (w := u) fun r => (hs r).contDiffAt
  have h := ((continuousMultilinearCurryFin1 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    ha).clm_apply (contDiff_const (c := v.val))
  have he : (fun x => remainder s u (x,v)) =
      fun x => u (x,v) - continuousMultilinearCurryFin1 ℝ E ℝ (a x) v.val := by
    funext x
    rw [RankTwo.one]
    rfl
  rw [he]
  exact (hs v).sub h

theorem normalized_support (s : Sampler E 1)
    (ho : ∀ x ∉ K, ∀ v, u (x,v) = 0) :
    ∀ x ∉ K, ∀ v, remainder s u (x,v) = 0 := by
  intro x hx v
  change u (x,v) - traceMap E 1 (s.lift (fun i => u (x,i.val))) v = 0
  rw [ho x hx,show (fun i : s.points => u (x,i.val)) = 0 from funext (fun i => ho _ hx _),
    map_zero,map_zero, Pi.zero_apply, sub_zero]

/-- Incoming data on all chords through the prescribed compact set.
The omitted direction of the sphere chart can be chosen independently
for each segment. -/
def incoming_chords [FiniteDimensional ℝ E] (s : Sampler E 1)
    (hk : IsCompact K) (hout : ∀ x ∉ K, ∀ v, u (x,v) = 0)
    (hs : ∀ v, ContDiff ℝ ∞ (fun x => u (x,v)))
    (κ : E × Vel E → G) (hc : ContinuousOn κ (K ×ˢ univ))
    (atlas : ∀ p : G, Atlas.Patch G H p)
    (segments : ∀ p, ∀ q ∈ κ '' (K ×ˢ univ), (atlas p).block ∈ 𝓝 q →
      Σ c : VelocityChart E V, GeodesicSegment K c (remainder s u) κ (atlas p) q) :
    Chords G H V (Form E) K (remainder s u) where
  κ := κ
  cont := hc
  atlas := atlas
  charts p q hq hi := (segments p q hq hi).2.toChord hk.isClosed
    (normalized_support s hout) (normalized_smooth s hs)

end
end OnePatch.Physical.Geometry.Contour
