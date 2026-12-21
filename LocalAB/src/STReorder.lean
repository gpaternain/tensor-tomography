import STScale
import STLocal

/-! Transport the quadratic acceleration through the linear chart before
constructing the joint compact coefficient family. -/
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

private def pushAccel (J : (ℝ × Z) ≃L[ℝ] Plane) (A : Acceleration Z) (x : ℝ × Plane) :
    (ℝ × Plane) →L[ℝ] (ℝ × Plane) →L[ℝ] (ℝ × Plane) :=
  let P := (K J).toContinuousLinearMap
  let B := (K J).symm.toContinuousLinearMap
  let C := ContinuousLinearMap.compL ℝ (Space Z) (Space Z) (ℝ × Plane) P
  let D := (ContinuousLinearMap.compL ℝ (ℝ × Plane) (Space Z) (ℝ × Plane)).flip B
  D.comp ((C.comp (A (B x))).comp B)

private theorem push_smooth (J : (ℝ × Z) ≃L[ℝ] Plane) (A : Acceleration Z)
    (hs : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (pushAccel J A) := by
  unfold pushAccel
  exact contDiff_const.clm_comp
    ((contDiff_const.clm_comp (hs.comp (K J).symm.contDiff)).clm_comp contDiff_const)

private theorem push_diag (J : (ℝ × Z) ≃L[ℝ] Plane) (A : Acceleration Z)
    (ε : ℝ) (z : (ℝ × Plane) × Plane) :
    pushAccel J A (ε • z.1) (1,z.2) (1,z.2) =
      K J (A (scale J ε z).1 (dir (scale J ε z).2) (dir (scale J ε z).2)) := by
  change K J (A ((K J).symm (ε • z.1)) ((K J).symm (1,z.2)) ((K J).symm (1,z.2))) = _
  rw [map_smul]
  rfl

theorem scaled_spray_exists (J : (ℝ × Z) ≃L[ℝ] Plane) (A : Acceleration Z)
    (hs : ContDiff ℝ ∞ A) :
    ∃ (ι : Type) (R : LocalSpray Plane ι),
      (∀ y q, R.χ y q ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ᶠ z : ℝ × ((ℝ × Plane) × Plane) in 𝓝 0,
        R.χ z.2.1 z.2.2 = 1 ∧
        scale J z.1 (R.field z.1 z.2) = z.1 • field A (scale J z.1 z.2) ∧
        R.lower z.1 z.2.1 z.2.2 = z.1 * speed A (scale J z.1 z.2) := by
  obtain ⟨ι,R,hχ,h1,hg⟩ := local_spray_exists (pushAccel J A) (push_smooth J A hs)
  refine ⟨ι,R,hχ,?_⟩
  have ht : Tendsto Prod.snd (𝓝 (0 : ℝ × ((ℝ × Plane) × Plane))) (𝓝 0) :=
    continuous_snd.tendsto 0
  filter_upwards [ht.eventually h1,hg] with z hz he
  dsimp only at he
  rw [push_diag J A z.1 z.2] at he
  refine ⟨hz, Prod.ext rfl ?_, he.2⟩
  let a := A (scale J z.1 z.2).1 (dir (scale J z.1 z.2).2) (dir (scale J z.1 z.2).2)
  change J.symm (R.g z.1 z.2.1 z.2.2) = z.1 • ((a.1,a.2.2) - a.2.1 • J.symm z.2.2)
  rw [he.1]
  change J.symm (z.1 • (J (a.1,a.2.2) - a.2.1 • z.2.2)) = _
  rw [map_smul,map_sub,map_smul,J.symm_apply_apply]

end SprayPatch
end
end OnePatch.Physical.Geometry.Contour
