import ContactBaseMotion

/-! Pull back the quadratic source to the adapted velocity coordinates.
The inverse is required only on the patch of the forward chart. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {c : VelocityChart E V} {w : E × V → ℝ} {p : E × V} {s : E → ℝ}
    {C : ContactChart Z c.ev p s}

namespace FrameTransport
variable (T : FrameTransport c w)

/-- The bilinear representative of the source in any inverse frame.
Symmetrization is unnecessary for the diagonal evaluation. -/
def sourceBilinear (a : E → Form E) (x : E) (L : Space Z →L[ℝ] E) :
    Space Z →ₗ[ℝ] Space Z →ₗ[ℝ] ℂ where
  toFun v := {
    toFun := fun u => ((pair (T.f x) (L v) (L u) - cov T.g a x (L v) (L u) : ℝ) : ℂ)
    map_add' := by
      intro u z
      simp [pair,cov,map_add]
      ring
    map_smul' := by
      intro t u
      simp [pair,cov,map_smul,Complex.real_smul]
      ring }
  map_add' := by
    intro v z
    apply LinearMap.ext
    intro u
    simp [pair,cov,map_add]
    ring
  map_smul' := by
    intro t v
    apply LinearMap.ext
    intro u
    simp [pair,cov,map_smul,Complex.real_smul]
    ring

variable [CompleteSpace E]

theorem cone_source (_h : ContactChart.Adapted c p s T.g.σ C) (a : E → Form E)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hi : (T.matrix C.χ p.1).IsInvertible) :
    ∃ B : Space Z → Space Z →ₗ[ℝ] Space Z →ₗ[ℝ] ℂ,
      ∀ᶠ z in 𝓝 p, ∀ v : E,
        B (C.χ z.1) (T.matrix C.χ z.1 v) (T.matrix C.χ z.1 v) =
          ((diag (T.f z.1) v - cov T.g a z.1 v v : ℝ) : ℂ) := by
  have hm : ContinuousAt (T.matrix C.χ) p.1 :=
    ((C.smooth.self_of_nhds.fderiv_right (m := ∞) (by simp)).clm_comp
      hσ.self_of_nhds).continuousAt
  have hn := (ContactChart.inverse_near hm hi).2
  refine ⟨fun x => T.sourceBilinear a (C.base x) (T.matrix C.χ (C.base x)).inverse,?_⟩
  filter_upwards [C.inverse,(continuousAt_fst (p := p)).tendsto.eventually hn] with z hz hL
  intro v
  rw [hz.1]
  have hv : (T.matrix C.χ z.1).inverse (T.matrix C.χ z.1 v) = v :=
    hL.inverse_apply_eq.mpr rfl
  simp only [sourceBilinear,LinearMap.coe_mk,AddHom.coe_mk,hv,RankTwo.two]

end FrameTransport

end
end OnePatch.Physical.Geometry.Contour
