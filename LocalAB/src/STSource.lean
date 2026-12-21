import STScale
import STQuadratic

/-! The real change of variables preserves affine slope data and sends the
projective transport equation to the required local quadratic source. -/
namespace OnePatch.Physical.Geometry.Contour
open Filter Function Module Real OnePatch.Angular.Calculus.Realization
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6400

open OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry OnePatch.Midpoint

namespace SprayPatch
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable {F : Space Z → ℝ × Z → ℂ} {A : Acceleration Z}
    {f : Space Z → Space Z →L[ℝ] Space Z →L[ℝ] ℂ}
    {ι : Type} {R : LocalSpray Plane ι}
    {ε : ℝ} {z : (ℝ × Plane) × Plane}

theorem scaled_affine (J : (ℝ × Z) ≃L[ℝ] Plane) (h : affine F (scale J ε z)) :
    QuadraticSlope (curry (uncurry F ∘ scale J ε)) z.1 z.2 := by
  obtain ⟨L,hL⟩ := h
  let T := (0 : Plane →L[ℝ] ℝ).prod J.symm.toContinuousLinearMap
  refine linear_slope (1,0) T L ?_
  filter_upwards [(J.symm.continuous.tendsto z.2).eventually hL] with q hq
  have he : (1,0) + T q = ((1:ℝ), J.symm q) := by simp [T]
  rw [he]
  exact hq

private theorem split_drift {u : (ℝ × Plane) × Plane → ℂ}
    (hu : DifferentiableAt ℝ u z) :
    driftSource (fun _ _ => 1) (R.g ε) (R.lower ε) (curry u) z.1 z.2 =
    fderiv ℝ u z (R.field ε z) + (R.lower ε z.1 z.2 : ℂ) * u z := by
  obtain ⟨y,q⟩ := z
  have hd := hu.hasFDerivAt
  have hy := hd.comp (f := fun t : ℝ × Plane => (t,q)) y
    ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const q y))
  have hq := hd.comp (f := fun t : Plane => (y,t)) q
    ((hasFDerivAt_const (𝕜 := ℝ) y q).prodMk (hasFDerivAt_id q))
  have e : R.field ε (y,q) = ((1,q),0) + ((0 : ℝ × Plane),R.g ε y q) := by
    simp [LocalSpray.field]
  rw [driftSource,Complex.ofReal_one,one_mul,← add_assoc,e,map_add]
  change fderiv ℝ (u ∘ (fun t : ℝ × Plane => (t,q))) y (1,q) +
    fderiv ℝ (u ∘ (fun t : Plane => (y,t))) q (R.g ε y q) + _ = _
  rw [hy.fderiv,hq.fderiv]
  rfl

private theorem scaled_pde (J : (ℝ × Z) ≃L[ℝ] Plane)
    (he : scale J ε (R.field ε z) = ε • field A (scale J ε z))
    (hl : R.lower ε z.1 z.2 = ε * speed A (scale J ε z))
    (hd : ContDiffAt ℝ ∞ (uncurry F) (scale J ε z)) (hp : pde A F f (scale J ε z)) :
    driftSource (fun _ _ => 1) (R.g ε) (R.lower ε)
      (curry (uncurry F ∘ scale J ε)) z.1 z.2 =
    ε • f (scale J ε z).1 (dir (scale J ε z).2) (dir (scale J ε z).2) := by
  have hF := hd.differentiableAt (by simp)
  have hs := (scale J ε).differentiableAt (x := z)
  unfold pde at hp
  rw [split_drift (hF.comp z hs),fderiv_comp z hF hs,(scale J ε).fderiv,
    ContinuousLinearMap.comp_apply,he,hl,map_smul,← hp,smul_add,Complex.ofReal_mul,mul_assoc]
  rfl

theorem scaled_source (J : (ℝ × Z) ≃L[ℝ] Plane)
    (h : ∀ᶠ w in 𝓝 z,
      scale J ε (R.field ε w) = ε • field A (scale J ε w) ∧
      R.lower ε w.1 w.2 = ε * speed A (scale J ε w) ∧
      ContDiffAt ℝ ∞ (uncurry F) (scale J ε w) ∧ pde A F f (scale J ε w)) :
    QuadraticSlope (driftSource (fun _ _ => 1) (R.g ε) (R.lower ε)
      (curry (uncurry F ∘ scale J ε))) z.1 z.2 := by
  let T := (0 : Plane →L[ℝ] ℝ).prod J.symm.toContinuousLinearMap
  let L := (ContactChart.reorder Z).symm.toContinuousLinearMap.comp T
  refine bilinear_slope (0,1,0) L (ε • f (scale J ε z).1) ?_
  have ht : Tendsto (fun q : Plane => (z.1,q)) (𝓝 z.2) (𝓝 z) :=
    (continuous_const.prodMk continuous_id).tendsto z.2
  filter_upwards [ht.eventually h] with q hq
  obtain ⟨he,hl,hd,hp⟩ := hq
  have ei : (0,1,0) + L q = dir (J.symm q) := by
    change ((0,1,0) : Space Z) + ((J.symm q).1,0,(J.symm q).2) = _
    simp [dir]
  rw [ei]
  exact scaled_pde J he hl hd hp

end SprayPatch
end
end OnePatch.Physical.Geometry.Contour
