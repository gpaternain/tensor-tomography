import SNFlow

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

/-- Forward coordinates on the extension, with a single angular chart along
each marked chord. Transversality is the absence of a nonzero infinitesimal
change of ray fixing both base points. -/
structure RayCoordinates (K : Set E) (g : RankTwo.Frame E) (c : VelocityChart E V)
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
  transverse : ∀ t ∈ Ioo start stop, ∀ u ∈ Ioo start stop, t ≠ u →
    ∀ v w : V, fderiv ℝ (a.coord ∘ κ ∘ c.lift) (path t) (0,v) =
      fderiv ℝ (a.coord ∘ κ ∘ c.lift) (path u) (0,w) → v = 0 ∧ w = 0

namespace RayCoordinates
variable (S : RayCoordinates K g c κ a q)

def transport : FrameTransport c ((0 : E × Vel E → ℝ) ∘ c.lift) where
  g := g
  f := 0
  X := S.X
  base := S.base
  turn := S.turn
  smooth := differentiable_const 0
  equation := by
    intro z
    change fderiv ℝ (fun _ : E × V => (0 : ℝ)) z _ = _
    rw [fderiv_const_apply]
    rfl

theorem vel {t : ℝ} (ht : t ∈ Ioo S.start S.stop) :
    ∀ᶠ r in 𝓝 t, HasDerivAt S.path (S.transport.X (S.path r)) r :=
  (isOpen_Ioo.eventually_mem ht).mono fun r hr => S.velocity r (Ioo_subset_Icc_self hr)

theorem elapsed {t u : ℝ} (ht : t ∈ Ioo S.start S.stop) (hu : u ∈ Ioo S.start S.stop) :
    S.time (S.path t) + (u-t) = S.time (S.path u) := by
  let f := S.time ∘ S.path
  let b := fun u => S.time (S.path t) + (u-t)
  have hf : ∀ r ∈ Ioo S.start S.stop, HasDerivAt f 1 r := by
    intro r hr
    have hd := ((S.smooth r hr).self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      r (S.velocity r (Ioo_subset_Icc_self hr))
    rw [(S.straight r hr).self_of_nhds] at hd
    exact hd.fst
  have hb (r : ℝ) : HasDerivAt b 1 r := ((hasDerivAt_id' r).sub_const t).const_add _
  have he : EqOn f b (Ioo S.start S.stop) :=
    isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo S.start S.stop).isPreconnected
      (fun r hr => (hf r hr).differentiableAt.differentiableWithinAt)
      (fun r _ => (hb r).differentiableAt.differentiableWithinAt)
      (fun r hr => (hf r hr).deriv.trans (hb r).deriv.symm) ht (by simp [f,b])
  exact (he hu).symm

end RayCoordinates

end
end OnePatch.Physical.Geometry.Contour
