import JetLineHol

/-! Pointwise CR identities on the whole open seven-box, before the
cutoff, including both families of unweighted first derivatives. -/
namespace OnePatch.Physical.Geometry.Contour
open Recenter Boxes Topology Laurent Laurent.Circle Concrete Filter Set Metric MeasureTheory Reflected
open scoped BoundedContinuousFunction ContDiff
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


theorem buffered_base_cr (g : Extension T ρ r F P L W)
    (hu : ContDiff ℝ ∞ U)
    (haU : ∀ x ∈ ball 0 (r/2), ∀ θ, U x θ = continued L W (x,point (T/2) θ))
    (i : Index V a) (ha : a ≤ 1/100) (hc : 0 < c) (hc' : c ≤ 1/200)
    (h : 2*a < (r/4)^2) {k : Phase V → ℂ} (hk : ContDiff ℝ ∞ k)
    (he : ∀ p ∈ closedOmega V c c 7, k =ᶠ[𝓝 p] unbuffered T U i)
    {p : Phase V} (hp : p ∈ omega V c c 7) (u : V) :
    partialD (0,u) k p = Complex.I * partialD (Boxes.slope u) k p ∧
    ∀ (y : ℝ) (b : V),
      partialD (0,u) (partialD (baseAxis y b) k) p =
        Complex.I * partialD (Boxes.slope u) (partialD (baseAxis y b) k) p := by
  obtain ⟨hU,hJ⟩ := g.affine_analytic hu haU
  have h₈ : p ∈ omega V c c 8 :=
    prod_mono (ball_subset_ball (by linarith : 7*c ≤ 8*c))
      (ball_subset_ball (by linarith : 7*c ≤ 8*c)) hp
  have hi : omega V c c 7 ⊆ closedOmega V c c 7 :=
    prod_mono ball_subset_closedBall ball_subset_closedBall
  refine ⟨jet_line_cr hU g.positive i ha hc' g.patch h h₈
    (hk.differentiable (by simp) p) (he _ (hi hp)) u,?_⟩
  intro y b
  apply jet_line_cr (hJ (scaledAxis i y b)) g.positive i ha hc' g.patch h h₈
    ((partial_smooth hk _).differentiable (by simp) p) _ u
  have ho : IsOpen (omega V c c 7) := isOpen_ball.prod isOpen_ball
  filter_upwards [ho.mem_nhds hp] with x hx
  exact baseAxis_derivative g.positive hu i (he x (hi hx)) y b

end
end OnePatch.Physical.Geometry.Contour
