import JetLineCR

/-! A single line criterion applies both to the trace and to every real
first derivative. The operator norm bound is independent of the centre. -/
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


def AffineAnalytic (r : ℝ) (U : CSite V → ℝ →ᵇ ℂ) : Prop :=
  ContDiff ℝ ∞ U ∧ ∀ (q : CSite V) (u : V) (z : ℂ),
    affineSlope q u z ∈ ball 0 (r/2) →
      ∀ θ, DifferentiableAt ℂ (fun w => U (affineSlope q u w) θ) z

theorem Extension.affine_analytic (g : Extension T ρ r F P L W) (hu : ContDiff ℝ ∞ U)
    (he : ∀ x ∈ ball 0 (r/2), ∀ θ, U x θ = continued L W (x,point (T/2) θ)) :
    AffineAnalytic r U ∧ ∀ v : CSite V, AffineAnalytic r (jetTrace U v) := by
  exact ⟨⟨hu,fun _ _ _ hi => g.affine_eval he hi⟩,
    fun v => ⟨jetTrace_smooth hu v,fun _ _ _ hi => g.jet_eval hu he v hi⟩⟩

theorem AffineAnalytic.regular (hU : AffineAnalytic r U) (ht : 0 < T)
    (q : X → CSite V) (u : V) (hq : Continuous q)
    (hi : ∀ z ∈ D, ∀ x, affineSlope (q x) u z ∈ ball 0 (r/2))
    {η : ℂ × X → ℂ} (hη : Regular D η) :
    Regular D (fun p => complexIntegral (T/2) (U (affineSlope (q p.2) u p.1)) (η p)) := by
  have hp := affine_lines (0 : (ℝ × V) →L[ℝ] ℂ) q u hq hi
  obtain ⟨d,hd,hd'⟩ := hp.real
  have hu := hU.1
  refine regular_complex_line (half_pos ht) (hu.continuous.comp_continuousOn hp.cont)
    (((hu.continuous_fderiv (by simp)).comp_continuousOn hp.cont).clm_apply hd) ?_ hη
  intro z hz x
  obtain ⟨hdp,eq⟩ := hd' z hz x
  have diff := (hu.differentiable (by simp) _).hasFDerivAt.comp z hdp
  have hh := circle_line (f := fun w => U (affineSlope (q x) u w)) diff.differentiableAt
  have e : fderiv ℝ (fun w => U (affineSlope (q x) u w)) z 1 =
      fderiv ℝ U (affineSlope (q x) u z) (d (z,x)) := by
    rw [show fderiv ℝ (fun w => U (affineSlope (q x) u w)) z = _ from diff.fderiv,
      ContinuousLinearMap.comp_apply,eq]
  rw [e] at hh
  exact hh (hU.2 _ _ _ (hi z hz x))

theorem AffineAnalytic.placed (hU : AffineAnalytic r U) (ht : 0 < T)
    (i : Index V a) (ha : a ≤ 1/100) (hc : c ≤ 1/200)
    (hr : 0 < r) (h : 2*a < (r/4)^2)
    (q : X → Phase V) (u : V) (hq : Continuous q)
    (hin : ∀ z ∈ D, ∀ x, verticalShift u z (q x) ∈ omega V c c 8)
    {η : ℂ × X → ℂ} (hη : Regular D η) :
    Regular D (fun p => complexIntegral (T/2)
      (U (complexPlace i (verticalShift u p.1 (q p.2)))) (η p)) := by
  simp_rw [vertical_place]
  apply hU.regular ht (fun x => complexPlace i (q x)) _
    ((complexPlace_smooth i).continuous.comp hq) _ hη
  intro z hz x
  rw [← vertical_place]
  exact complexPlace_inside i ha hc hr h (hin z hz x)

theorem trace_jet_bound (hu : ContDiff ℝ ∞ U) (hk : HasCompactSupport U) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x, ‖U x‖ ≤ M) ∧
      ∀ v : CSite V, ‖v‖ ≤ 1 → ∀ x, ‖jetTrace U v x‖ ≤ M := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hu.continuous
  obtain ⟨C,hC⟩ := (hk.fderiv ℝ).exists_bound_of_continuous (hu.continuous_fderiv (by simp))
  refine ⟨max B C, (norm_nonneg (U 0)).trans ((hB _).trans (le_max_left _ _)),
    fun x => (hB x).trans (le_max_left _ _),?_⟩
  intro v hv x
  exact ((fderiv ℝ U x).le_opNorm v).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hv).trans ((hC x).trans (le_max_right _ _)))

end
end OnePatch.Physical.Geometry.Contour
