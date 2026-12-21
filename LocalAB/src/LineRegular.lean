import TraceSignals

/-! The real differential on the two slope directions is complex linear
along each translated complex line. The same fixed open disc works
for every centre of the compact three-box. -/
namespace OnePatch.Physical.Geometry.Contour
open Boxes Set Metric
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 140000

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {F : Phase V → H} {c : ℝ}

private theorem line_derivative (u : V) (x : Coord V) (z : ℂ)
    (hf : DifferentiableAt ℝ F (x + shift 0 (z.re • u),z.im • u))
    (hcr : fderiv ℝ F (x + shift 0 (z.re • u),z.im • u) (0,u) =
      Complex.I • fderiv ℝ F (x + shift 0 (z.re • u),z.im • u) (shift 0 u,0)) :
    HasDerivAt (fun l => BoxMass.line F u l x)
      (fderiv ℝ F (x + shift 0 (z.re • u),z.im • u) (shift 0 u,0)) z := by
  let L : ℂ →L[ℝ] Phase V :=
    Complex.reCLM.smulRight (shift 0 u,0) + Complex.imCLM.smulRight (0,u)
  let h : ℂ → Phase V := fun l => (x + shift 0 (l.re • u),l.im • u)
  have he : h = fun l => (x,0) + L l := by
    funext l
    simp [h,L,shift]
  have hd : HasFDerivAt h L z := by
    rw [he]
    exact L.hasFDerivAt.const_add _
  have Hf : HasFDerivAt (fun l => BoxMass.line F u l x) ((fderiv ℝ F (h z)).comp L) z :=
    hf.hasFDerivAt.comp z hd
  rw [hasDerivAt_iff_hasFDerivAt]
  apply hasFDerivAt_of_restrictScalars ℝ Hf
  apply ContinuousLinearMap.ext
  intro w
  change w • (fderiv ℝ F (h z) (shift 0 u,0)) =
    fderiv ℝ F (h z) (w.re • ((shift 0 u,0) : Phase V) + w.im • ((0,u) : Phase V))
  change fderiv ℝ F (h z) (0,u) = Complex.I • fderiv ℝ F (h z) (shift 0 u,0) at hcr
  rw [map_add,map_smul,map_smul,hcr,← Complex.coe_smul,← Complex.coe_smul,
    smul_smul,← add_smul,Complex.re_add_im]

theorem line_regular (hc : 0 < c) (hf : ContDiffOn ℝ 1 F (omega V c c 7))
    (hcr : ∀ x ∈ omega V c c 7, ∀ u : V, ‖u‖ ≤ 1 →
      fderiv ℝ F x (0,u) = Complex.I • fderiv ℝ F x (shift 0 u,0)) :
    BoxMass.regular F c := by
  intro u hu
  let U := ball (0 : ℂ) (2*c)
  let h : ℂ × ↥(closedQ V (3*c)) → Phase V :=
    fun p => (p.2.val + shift 0 (p.1.re • u),p.1.im • u)
  have ho : IsOpen (omega V c c 7) := isOpen_ball.prod isOpen_ball
  have hh : Continuous h := by unfold h shift; fun_prop
  have hs : MapsTo h (U ×ˢ univ) (omega V c c 7) :=
    fun p hp => fixed_line hc hu hp.1 p.2.property
  refine ⟨U,fun p => fderiv ℝ F (h p) (shift 0 u,0),isOpen_ball,
    closedBall_subset_ball (by linarith : c < 2*c),
    hf.continuousOn.comp hh.continuousOn hs,?_,?_⟩
  · exact ((hf.continuousOn_fderiv_of_isOpen ho le_rfl).comp hh.continuousOn hs).clm_apply
      continuousOn_const
  intro z hz x
  have hm := fixed_line hc hu hz x.property
  exact line_derivative u x.val z
    ((hf.differentiableOn le_rfl).differentiableAt (ho.mem_nhds hm)) (hcr _ hm u hu)

end
end OnePatch.Physical.Geometry.Contour
