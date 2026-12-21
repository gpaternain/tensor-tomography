import RChartQuadratic

/-! Contact coordinates with vanishing transverse geodesic acceleration.
The support function itself remains the first coordinate. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology OnePatch.Boundary OnePatch.RankTwo
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 160000

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {c : VelocityChart E V} {w : E × V → ℝ} {p : E × V} {s : E → ℝ}
    {C : ContactChart Z c.ev p s}

namespace FrameTransport
variable (T : FrameTransport c w)

/-- Differentiate the tail of the coordinate velocity. -/
theorem tail_motion {r : E → ℝ × Z} {x : E}
    (hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ s y) (hr : ContDiff ℝ ∞ r)
    (hσ : ContDiffAt ℝ ∞ T.g.σ x) (u : E) :
    (T.acceleration (fun y => (s y,r y)) x u u).2 =
      fderiv ℝ (fun y => fderiv ℝ r y (T.g.σ y u)) x (T.g.σ x u) -
      fderiv ℝ r x (T.g.σ x (T.g.Γ x u u)) := by
  let χ := fun y => (s y,r y)
  let L : Space Z →L[ℝ] ℝ × Z := ContinuousLinearMap.snd ℝ ℝ (ℝ × Z)
  have hm := (T.smooth_matrix (χ := χ)
    (hs.self_of_nhds.prodMk hr.contDiffAt) hσ).differentiableAt (by simp)
  have he : ∀ᶠ y in 𝓝 x, ∀ v, L (T.matrix χ y v) = fderiv ℝ r y (T.g.σ y v) := by
    filter_upwards [hs] with y hy
    intro v
    have hd : HasFDerivAt χ _ y := (hy.differentiableAt (by simp)).hasFDerivAt.prodMk
      (hr.differentiable (by simp) y).hasFDerivAt
    rw [matrix,hd.fderiv]
    rfl
  have h₁ : (fun y => fderiv ℝ r y (T.g.σ y u)) =ᶠ[𝓝 x]
      L ∘ (fun y => T.matrix χ y u) := he.mono fun y hy => (hy u).symm
  have hd := L.hasFDerivAt.comp x (hm.hasFDerivAt.clm_apply (hasFDerivAt_const u x))
  rw [h₁.fderiv_eq,hd.fderiv,← he.self_of_nhds]
  change L (fderiv ℝ (T.matrix χ) x (T.g.σ x u) u - T.matrix χ x (T.g.Γ x u u)) = _
  simp only [map_sub,ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.zero_apply,map_zero,zero_add]

/-- Vanishing in the original velocity variables suffices. -/
def NormalAt (χ : E → Space Z) (x : E) : Prop :=
  ∀ u : E, (T.acceleration χ x u u).2 = 0

theorem normal_quad {x : E}
    (hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ s y)
    (hσ : ContDiffAt ℝ ∞ T.g.σ x) (hi : (T.g.σ x).IsInvertible)
    (B : E →L[ℝ] ℝ × Z) :
    T.NormalAt (fun y => (s y,NormalTail.quad B (NormalTail.correction B x T.g) x y)) x := by
  intro u
  rw [T.tail_motion hs (NormalTail.smooth _ _ _) hσ,
    NormalTail.cancel B x T.g (hσ.differentiableAt (by simp)) hi,sub_self]

theorem normal_coordinates {χ : E → Space Z} {x : E}
    (hn : T.NormalAt χ x) (u : Space Z) :
    (T.coordinateAcceleration χ x u u).2 = 0 :=
  hn ((T.matrix χ x).inverse u)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]

/-- There is an adapted chart for each regular support contact, with
all Christoffel symbols in the nonlevel outputs zero at the centre
after symmetrization. -/
theorem exists_normal (p : E × V) (s : E → ℝ)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x) (hi : (T.g.σ p.1).IsInvertible)
    (dim : Module.finrank ℝ E = 2 + Module.finrank ℝ Z)
    (hs : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ s x) (hz : s p.1 = 0)
    (hn : fderiv ℝ s p.1 ≠ 0)
    (ht : fderiv ℝ s p.1 (T.g.σ p.1 (c.θ p.2).val) = 0) :
    ∃ C : ContactChart Z c.ev p s, ContactChart.Adapted c p s T.g.σ C ∧
      T.NormalAt C.χ p.1 := by
  have hv : T.g.σ p.1 (c.θ p.2).val ≠ 0 := by
    obtain ⟨e,he⟩ := hi
    rw [← he,ContinuousLinearEquiv.coe_coe]
    exact (map_ne_zero_iff e e.injective).mpr
      (norm_ne_zero_iff.mp ((c.θ p.2).property.trans_ne one_ne_zero))
  obtain ⟨A,hA,ha⟩ := ContactChart.exists_axes dim hn hv ht
  let B := (ContinuousLinearMap.snd ℝ ℝ (ℝ × Z)).comp (A : E →L[ℝ] Space Z)
  let K := NormalTail.correction B p.1 T.g
  let r := NormalTail.quad B K p.1
  let χ := fun x => (s x,r x)
  have hχ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ χ x := by
    filter_upwards [hs] with x hx
    exact hx.prodMk (NormalTail.smooth B K p.1).contDiffAt
  have h0 : χ p.1 = 0 := Prod.ext hz (NormalTail.center B K _)
  have hd : HasFDerivAt χ (A : E →L[ℝ] Space Z) p.1 := by
    have he : (A : E →L[ℝ] Space Z) = (fderiv ℝ s p.1).prod B :=
      ContinuousLinearMap.ext fun x => Prod.ext (hA x) rfl
    rw [he]
    exact (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.prodMk
      (NormalTail.jet B K _)
  let C := ContactChart.ofCoordinates c p s T.g.σ hσ hi χ A hχ h0 hd (fun _ => rfl) ha
  refine ⟨C,⟨h0,fun _ => rfl,?_,fun _ => rfl,?_,fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩,
    T.normal_quad hs hσ.self_of_nhds hi B⟩
  · rw [← h0]
    exact (hχ.self_of_nhds.hasStrictFDerivAt' hd (by simp)).eventually_right_inverse
  · change ContactChart.frameMap χ T.g.σ p.1 (c.θ p.2).val = (1,0)
    simp only [ContactChart.frameMap,hd.fderiv,ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe,ha]
    rfl

end FrameTransport
end
end OnePatch.Physical.Geometry.Contour
