import IRFlatData
namespace OnePatch.Physical.Geometry.Contour.RayBall
open Set Filter Topology Function Metric OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Projection OnePatch.Ray Glancing
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : Frame E} {φ : ℝ × (E × E) → E × E} {R : ℝ}

variable {ρ : E → ℝ} {O : Set E} {z : E × E}

variable [FiniteDimensional ℝ E]

private theorem flat_along :
    along (leviFrame (flatSigma (E := E))) ballFunction =
      fun z => ⟪z.1,z.2⟫ + ⟪z.1,z.2⟫ := by
  funext z
  have hd := (hasStrictFDerivAt_norm_sq z.1).hasFDerivAt.sub_const (1:ℝ)
  change fderiv ℝ ballFunction z.1 z.2 = _
  rw [show fderiv ℝ ballFunction z.1 = _ from hd.fderiv]
  simp [two_smul]

theorem flat_second (z : E × E) :
    fderiv ℝ (along (leviFrame flatSigma) ballFunction) z
      (geodesicField (leviFrame flatSigma) z) = 2 * ‖z.2‖ ^ 2 := by
  have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).inner ℝ hasFDerivAt_snd
  have hh : fderiv ℝ (fun y : E × E => ⟪y.1,y.2⟫ + ⟪y.1,y.2⟫) z = _ := (hd.add hd).fderiv
  rw [flat_along,flat_field,hh]
  simp [fderivInnerCLM_apply,real_inner_self_eq_norm_sq,two_mul]

theorem flat_pos (z : E × E) (_ : z.1 ∈ sphere (0:E) 1) (hu : ‖z.2‖ = 1)
    (_ : along (leviFrame flatSigma) ballFunction z = 0) :
    0 < fderiv ℝ (along (leviFrame flatSigma) ballFunction) z
      (geodesicField (leviFrame flatSigma) z) := by
  rw [flat_second,hu]
  norm_num

/-- The standard metric on a Euclidean ball satisfies all of the
geometric hypotheses, including those about the chosen extension.
Its zero data are exactly the vanishing straight-line integrals. -/
theorem flat_geometry :
    let g := leviFrame (flatSigma (E := E))
    GlobalFlow g straight ∧ StrictBoundary g ballFunction (ball (0:E) 1) ∧
    Escapes (flow g) ∧ ClosedNoConjugate (flow g) ∧
      ∀ f : E → Tensor E, ZeroData straight f ↔ ZeroData (flow g) f := by
  let g := leviFrame (flatSigma (E := E))
  have hσ : ContDiff ℝ ∞ g.σ := flat_smooth
  have hΓ : ContDiff ℝ ∞ g.Γ := leviFrame_smooth flat_smooth flat_invertible
  have H : GlobalFlow g (flow g) := Classical.epsilon_spec
    (show ∃ φ, GlobalFlow g φ from ⟨straight,straight_flow⟩)
  obtain ⟨he,hn,hz⟩ := independence straight_flow H hσ hΓ
  exact ⟨straight_flow,strict_ball flat_pos,he.mp straight_escape,hn.mp straight_noConjugate,hz⟩


end
end OnePatch.Physical.Geometry.Contour.RayBall
