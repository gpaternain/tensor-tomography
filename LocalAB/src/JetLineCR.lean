import AffineLines
import MixedExterior

/-! Differentiate the actual smooth circle trace in a fixed real direction.
The open product used for commuting derivatives is local at each point of
the translated line, so a uniform holomorphic neighbourhood is unnecessary. -/
namespace OnePatch.Physical.Geometry.Contour
open Recenter Boxes Topology Laurent Laurent.Circle Concrete Filter Set Metric MeasureTheory Reflected
open scoped BoundedContinuousFunction ContDiff ENat
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V Y X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    [TopologicalSpace X] {D : Set ℂ}
    {T ρ r a c : ℝ} {F : Space V → ℝ × V → ℂ}
    {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {L : (ℝ × V) →L[ℝ] Y} {W : Space V × Y → ℂ}
    {U : CSite V → ℝ →ᵇ ℂ}


def jetTrace (U : CSite V → ℝ →ᵇ ℂ) (v x : CSite V) :=
  fderiv ℝ U x v

theorem jetTrace_smooth (hu : ContDiff ℝ ∞ U) (v : CSite V) :
    ContDiff ℝ ∞ (jetTrace U v) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem affineSlope_joint (u : V) :
    ContDiff ℝ ∞ (fun p : CSite V × ℂ => affineSlope p.1 u p.2) :=
  contDiff_fst.fst.prodMk ((contDiff_fst.snd.fst.add
    ((Complex.reCLM.contDiff.comp contDiff_snd).smul contDiff_const)).prodMk
    (contDiff_fst.snd.snd.add ((Complex.imCLM.contDiff.comp contDiff_snd).smul contDiff_const)))

theorem Extension.affine_eval (g : Extension T ρ r F P L W)
    (he : ∀ x ∈ ball 0 (r/2), ∀ θ, U x θ = continued L W (x,point (T/2) θ))
    {q : CSite V} {u : V} {z : ℂ} (hi : affineSlope q u z ∈ ball 0 (r/2)) (θ : ℝ) :
    DifferentiableAt ℂ (fun w => U (affineSlope q u w) θ) z := by
  let S := {t | affineSlope q u t ∈ ball 0 (r/2)}
  have ho : IsOpen S := isOpen_ball.preimage ((affineSlope_joint u).continuous.comp
    (continuous_const.prodMk continuous_id))
  have hp := affine_lines (D := S) (r := r) L (fun _ : Unit => q) u continuous_const
    (fun _ hw _ => hw)
  let v := point (T/2) θ
  have hs := g.valid (ball_subset_ball (half_lt_self g.patch).le hi)
    (point_norm (half_pos g.positive) θ)
  have hw : DifferentiableAt ℂ (fun y => W (q.1,y)) (v⁻¹ • liftedSlope L (affineSlope q u z)) :=
    g.holo _ hs.1 _ hs.2
  have dv : DifferentiableAt ℂ (fun w => v⁻¹ • liftedSlope L (affineSlope q u w)) z :=
    (hp.vertical z hi ()).const_smul v⁻¹
  have e : (fun w => U (affineSlope q u w) θ) =ᶠ[𝓝 z]
      (fun w => v * W (q.1, v⁻¹ • liftedSlope L (affineSlope q u w))) := by
    filter_upwards [ho.mem_nhds hi] with w hw'
    rw [he _ hw']
    rfl
  have dd := hw.comp z dv
  exact (dd.const_mul v).congr_of_eventuallyEq e

theorem Extension.jet_eval (g : Extension T ρ r F P L W) (hu : ContDiff ℝ ∞ U)
    (he : ∀ x ∈ ball 0 (r/2), ∀ θ, U x θ = continued L W (x,point (T/2) θ))
    (v : CSite V) {q : CSite V} {u : V} {z : ℂ}
    (hi : affineSlope q u z ∈ ball 0 (r/2)) (θ : ℝ) :
    DifferentiableAt ℂ (fun w => jetTrace U v (affineSlope q u w) θ) z := by
  let H := fun (x : CSite V) (w : ℂ) => U (affineSlope x u w) θ
  let E := BoundedContinuousFunction.evalCLM (β := ℂ) ℝ θ
  have hH : ContDiff ℝ ∞ (Function.uncurry H) :=
    E.contDiff.comp (hu.comp (affineSlope_joint u))
  obtain ⟨O,S,ho,hq,hs,hz,hsub⟩ := mem_nhds_prod_iff'.mp
    ((isOpen_ball.preimage (affineSlope_joint u).continuous).mem_nhds
      (show (q,z) ∈ (fun p : CSite V × ℂ => affineSlope p.1 u p.2) ⁻¹' ball 0 (r/2) from hi))
  have h := horizontal_holomorphic (H := H) ho hs
    (fun _ _ _ _ => hH.contDiffAt.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))
    (fun x hx w hw => g.affine_eval he (hsub (show (x,w) ∈ O ×ˢ S from ⟨hx,hw⟩)) θ)
    hq v hz
  apply h.congr_of_eventuallyEq
  filter_upwards with w
  let d : CSite V := (0,w.re • u,w.im • u)
  have e : (fun x => H x w) = E ∘ U ∘ (fun x => id x + d) := by
    funext x
    have hq' : affineSlope x u w = x + d := Prod.ext (by simp [affineSlope,d]) (Prod.ext rfl rfl)
    unfold H
    rw [hq']
    rfl
  have hd := E.hasFDerivAt.comp q
    ((hu.differentiable (by simp) _).hasFDerivAt.comp q ((hasFDerivAt_id q).add_const d))
  rw [e,hd.fderiv]
  have hq' : affineSlope q u w = q + d := Prod.ext (by simp [affineSlope,d]) (Prod.ext rfl rfl)
  rw [hq']
  rfl

end
end OnePatch.Physical.Geometry.Contour
