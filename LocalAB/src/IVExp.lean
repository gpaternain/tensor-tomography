import IVRescale

/-! Joint extension of the endpoint differential in time, base and unit velocity. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400


open Glancing

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {g : Frame E} {ρ : E → ℝ}
    {φ : ℝ × (E × E) → E × E}

/-- A smooth family in time, base and nonzero initial velocity, equal
to the exponential differential at the scaled velocity for positive time. -/
def expDiff (φ : ℝ × (E × E) → E × E) (z : ℝ × (E × E)) : E →L[ℝ] E :=
  fderiv ℝ (rescaledExp φ z.1 z.2.1) z.2.2

theorem expDiff_smooth (h : UnitEvolution g φ ρ) (z : ℝ × (E × E)) (hz : z.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (expDiff φ) z := by
  have hs : ContDiffAt ℝ ∞ (uncurry (fun a : ℝ × (E × E) =>
      rescaledExp φ a.1 a.2.1)) (z,z.2.2) :=
    (rescaledExp_smooth h z hz).comp (z,z.2.2)
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd))
  exact ContDiffAt.fderiv (f := fun a : ℝ × (E × E) => rescaledExp φ a.1 a.2.1)
    (g := fun a => a.2.2) hs contDiffAt_snd.snd (by simp)

theorem expDiff_cont (h : UnitEvolution g φ ρ) (z : ℝ × (E × E)) (hz : ‖z.2.2‖ = 1) :
    ContinuousAt (expDiff φ) z :=
  (expDiff_smooth h z (norm_ne_zero_iff.mp (by rw [hz]; norm_num))).continuousAt

theorem expDiff_zero (h : UnitEvolution g φ ρ) (x v : E) (hx : ρ x < 0) (_hv : ‖v‖ = 1) :
    expDiff φ (0,x,v) = g.σ x := by
  change fderiv ℝ (rescaledExp φ 0 x) v = _
  rw [show rescaledExp φ 0 x = g.σ x from funext (rescaledExp_zero h x hx)]
  exact (g.σ x).hasFDerivAt.fderiv

omit [FiniteDimensional ℝ E] in
theorem expFlow_nonzero_smooth (h : UnitEvolution g φ ρ) (x y : E) (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (expFlow φ x) y := by
  have hn : ContDiffAt ℝ ∞ (fun a : E => ‖a‖) y := contDiffAt_id.norm ℝ hy
  exact h.smooth.fst.contDiffAt.comp y
    (hn.prodMk (contDiffAt_const.prodMk ((hn.inv (norm_ne_zero_iff.mpr hy)).smul contDiffAt_id)))

theorem expDiff_pos (h : UnitEvolution g φ ρ) {t : ℝ} (ht : 0 < t) (x v : E) (hv : ‖v‖ = 1) :
    expDiff φ (t,x,v) = fderiv ℝ (expFlow φ x) (t • v) := by
  have hn : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  have he := (expFlow_nonzero_smooth h x _ (smul_ne_zero ht.ne' hn)).differentiableAt (by simp)
  have hd := (((he.hasFDerivAt.comp v ((hasFDerivAt_id v).const_smul t)).sub_const x).const_smul t⁻¹)
  change fderiv ℝ (rescaledExp φ t x) v = _
  rw [show rescaledExp φ t x = _ from funext (rescaledExp_pos h ht x)]
  refine hd.fderiv.trans ?_
  ext w
  change t⁻¹ • fderiv ℝ (expFlow φ x) (t • v) (t • w) = _
  rw [map_smul,inv_smul_smul₀ ht.ne']


end
end OnePatch.Physical.Geometry.Contour

