import ContactBaseMotion
import ChristoffelSpray

/-! The acceleration in the unpermuted base coordinates, with both
velocity arguments transformed by the inverse frame matrix. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {c : VelocityChart E V} {w : E × V → ℝ} {p : E × V} {s : E → ℝ}
    {C : ContactChart Z c.ev p s}

namespace FrameTransport
variable (T : FrameTransport c w)

/-- Bilinear acceleration with arguments in the original frame. -/
def frameAcceleration (χ : E → Space Z) (x : E) :
    E →L[ℝ] E →L[ℝ] Space Z :=
  (fderiv ℝ (T.matrix χ) x).comp (T.g.σ x) -
    (ContinuousLinearMap.compL ℝ E E (Space Z) (T.matrix χ x)).comp (T.g.Γ x)

/-- Bilinear acceleration with arguments in the new base coordinates. -/
def coordinateAcceleration (χ : E → Space Z) (x : E) :
    Space Z →L[ℝ] Space Z →L[ℝ] Space Z :=
  let A := (T.matrix χ x).inverse
  ((ContinuousLinearMap.compL ℝ (Space Z) E (Space Z)).flip A).comp
    ((T.frameAcceleration χ x).comp A)

theorem coordinateAcceleration_eval (χ : E → Space Z) (x : E)
    (hi : (T.matrix χ x).IsInvertible) (u v : E) :
    T.coordinateAcceleration χ x (T.matrix χ x u) (T.matrix χ x v) =
      T.acceleration χ x u v := by
  change T.frameAcceleration χ x ((T.matrix χ x).inverse (T.matrix χ x u))
    ((T.matrix χ x).inverse (T.matrix χ x v)) = _
  have hv (a : E) : (T.matrix χ x).inverse (T.matrix χ x a) = a :=
    hi.inverse_apply_eq.mpr rfl
  rw [hv, hv]
  rfl

theorem smooth_matrix {χ : E → Space Z} {x : E}
    (hχ : ContDiffAt ℝ ∞ χ x) (hσ : ContDiffAt ℝ ∞ T.g.σ x) :
    ContDiffAt ℝ ∞ (T.matrix χ) x :=
  (hχ.fderiv_right (m := ∞) (by simp)).clm_comp hσ

private theorem smooth_comp_left {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A →L[ℝ] B)
    {f : E → A} {x : E} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun y => L (f y)) x := L.contDiff.contDiffAt.comp x h

theorem coordinateAcceleration_smooth [CompleteSpace E] {χ : E → Space Z} {x : E}
    (hχ : ContDiffAt ℝ ∞ χ x) (hσ : ContDiffAt ℝ ∞ T.g.σ x)
    (hΓ : ContDiffAt ℝ ∞ T.g.Γ x) (hi : (T.matrix χ x).IsInvertible) :
    ContDiffAt ℝ ∞ (T.coordinateAcceleration χ) x := by
  have hm := T.smooth_matrix hχ hσ
  have hd := hm.fderiv_right (m := ∞) (by simp)
  have hA : ContDiffAt ℝ ∞ (fun x => (T.matrix χ x).inverse) x :=
    (hi.contDiffAt_map_inverse (n := ∞)).comp x hm
  have hg : ContDiffAt ℝ ∞ (fun y => ContinuousLinearMap.compL ℝ E E (Space Z)
      (T.matrix χ y)) x :=
    smooth_comp_left (A := E →L[ℝ] Space Z) (B := (E →L[ℝ] E) →L[ℝ] E →L[ℝ] Space Z)
      (ContinuousLinearMap.compL ℝ E E (Space Z)) hm
  have hf : ContDiffAt ℝ ∞ (T.frameAcceleration χ) x :=
    (hd.clm_comp hσ).sub (hg.clm_comp hΓ)
  have hi' : ContDiffAt ℝ ∞ (fun y => (ContinuousLinearMap.compL ℝ (Space Z) E
      (Space Z)).flip ((T.matrix χ y).inverse)) x :=
    smooth_comp_left (A := Space Z →L[ℝ] E) (B := (E →L[ℝ] Space Z) →L[ℝ] Space Z →L[ℝ] Space Z)
      (ContinuousLinearMap.compL ℝ (Space Z) E (Space Z)).flip hA
  exact hi'.clm_comp (hf.clm_comp hA)

variable [FiniteDimensional ℝ E]

theorem cone_acceleration (h : ContactChart.Adapted c p s T.g.σ C)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hΓ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.Γ x)
    (hi : (T.matrix C.χ p.1).IsInvertible)
    (hb : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ C.base y) :
    ∃ Γ : Acceleration Z, (∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ Γ y) ∧
      ∀ᶠ z in 𝓝 p, ∀ v : E, Γ (C.χ z.1) (T.matrix C.χ z.1 v) (T.matrix C.χ z.1 v) =
        T.acceleration C.χ z.1 v v := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hm := T.smooth_matrix C.smooth.self_of_nhds hσ.self_of_nhds
  have hinv : ∀ᶠ x in 𝓝 p.1, (T.matrix C.χ x).IsInvertible :=
    (ContactChart.inverse_near (Z := Z) hm.continuousAt hi).2
  refine ⟨T.coordinateAcceleration C.χ ∘ C.base, ?_, ?_⟩
  · have hback : Tendsto C.base (𝓝 (C.χ p.1)) (𝓝 p.1) := by rw [h.center]; exact C.back
    rw [← h.center] at hb ⊢
    filter_upwards [hb, hback.eventually C.smooth, hback.eventually hσ,
      hback.eventually hΓ, hback.eventually hinv] with y hy hχ hs hg hi'
    exact (T.coordinateAcceleration_smooth hχ hs hg hi').comp y hy
  · filter_upwards [C.inverse, (continuousAt_fst (p := p)).tendsto.eventually hinv]
      with z hz hi'
    intro v
    rw [Function.comp_apply, hz.1]
    exact T.coordinateAcceleration_eval C.χ z.1 hi' v v

end FrameTransport
end
end OnePatch.Physical.Geometry.Contour
