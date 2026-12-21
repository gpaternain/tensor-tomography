import CircleLineCR
import ComplexLines

namespace OnePatch.Physical.Geometry.Contour
open Laurent Laurent.Circle Metric Topology Filter Set Reflected
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 170000

variable {V Y X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    [TopologicalSpace X] {D : Set ℂ}
    {T ρ r : ℝ} {F : Space V → ℝ × V → ℂ}
    {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {L : (ℝ × V) →L[ℝ] Y} {W : Space V × Y → ℂ}

variable [FiniteDimensional ℝ V]

theorem Extension.translated (g : Extension T ρ r F P L W) :
    ∃ (U : CSite V → ℝ →ᵇ ℂ) (C : ℝ), ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧
      (∀ y ∈ ball (0 : Site V) (r/2),
        U (y.1,y.2,0) = uncut (half_pos g.positive) P y) ∧
      (∀ (p : ℂ × X → CSite V) (η : ℂ × X → ℂ), IsOpen D → Lines D r L p →
        Regular D η → Regular D (fun q => complexIntegral (T/2) (U (p q)) (η q))) ∧
      ∀ (p : ℂ × X → CSite V) (η : ℂ × X → ℂ) (a h : ℝ), 0 < h →
        (∀ z ∈ closedBall (0:ℂ) a, ∀ x, ‖η (z,x)‖ ≤ (3/2)/h) →
        ∀ z ∈ closedBall (0:ℂ) a, ∀ x, ‖complexIntegral (T/2) (U (p (z,x))) (η (z,x))‖ ≤
          C * Real.exp ((3*T/4)/h) := by
  obtain ⟨U,hu,hk,he⟩ := g.inner
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuous hu.continuous
  have ht := g.positive
  have hr := g.patch
  refine ⟨U,T/2 * M,hu,hk,?_,?_,?_⟩
  · intro y hy
    have h : (y.1,y.2,(0 : V)) ∈ ball (0 : CSite V) (r/2) := by
      simp only [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,norm_zero] at hy ⊢
      exact ⟨hy.1,hy.2,by positivity⟩
    ext θ
    rw [he _ h,g.exterior.values (ball_subset_ball (by linarith) hy)
      (show T/4 < T/2 by linarith) θ]
    simp [continued,liftedSlope,exteriorValue]
  · intro p η ho hp hη
    obtain ⟨d,hd,hd'⟩ := hp.real
    refine regular_complex_line (half_pos ht) (hu.continuous.comp_continuousOn hp.cont)
      (((hu.continuous_fderiv (by simp)).comp_continuousOn hp.cont).clm_apply hd) ?_ hη
    intro z hz x
    obtain ⟨hdp,eq⟩ := hd' z hz x
    have diff := (hu.differentiable (by simp) _).hasFDerivAt.comp z hdp
    have hh := circle_line (f := fun w => U (p (w,x))) diff.differentiableAt
    rw [show fderiv ℝ (fun w => U (p (w,x))) z = _ from diff.fderiv,
      ContinuousLinearMap.comp_apply,eq] at hh
    apply hh
    intro θ
    let v := point (T/2) θ
    have hs := g.valid (ball_subset_ball (half_lt_self hr).le (hp.inside z hz x))
      (point_norm (half_pos ht) θ)
    have hw := g.holo _ hs.1 _ hs.2
    have dv := (hp.vertical z hz x).const_smul v⁻¹
    have e : (fun w => U (p (w,x)) θ) =ᶠ[𝓝 z]
        (fun w => v * W ((p (z,x)).1, v⁻¹ • liftedSlope L (p (w,x)))) := by
      filter_upwards [ho.mem_nhds hz] with w hw'
      rw [he _ (hp.inside w hw' x)]
      unfold continued
      dsimp only
      rw [hp.base w hw',hp.base z hz]
    have dd := hw.comp z dv
    exact (dd.const_mul v).congr_of_eventuallyEq e
  intro p η a h hh hη
  exact complex_line_margin (U := fun q => U (p q)) ht hh (fun _ _ _ => hM _) hη

end
end OnePatch.Physical.Geometry.Contour
