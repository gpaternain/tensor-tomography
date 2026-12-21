import JMixedCircle
namespace OnePatch.Midpoint
open Filter Set Metric Complex MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5800
variable {Z F : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

variable [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

/-- At each step we restrict the complex derivative to real scalars by
a linear isometry. The estimate is on the real multilinear norm. -/
theorem iterated_bound {R s : ℝ} (hs : s < R) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Z → F) (M : ℝ), 0 ≤ M →
      DifferentiableOn ℂ g (ball 0 R) → (∀ z ∈ ball 0 R, ‖g z‖ ≤ M) →
      ∀ z ∈ ball 0 s, ‖iteratedFDeriv ℝ n g z‖ ≤ C * M := by
  induction n generalizing F R with
  | zero =>
    refine ⟨1,one_pos,fun g M _ _ hm z hz => ?_⟩
    rw [norm_iteratedFDeriv_zero,one_mul]
    exact hm z (ball_subset_ball hs.le hz)
  | succ n ih =>
    let u := (s+R)/2
    have hu : u < R := (div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      (by rw [mul_two]; exact add_lt_add_of_lt_of_le hs le_rfl)
    have hsu : s < u := (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      (by rw [mul_two]; exact add_lt_add_of_le_of_lt le_rfl hs)
    obtain ⟨C,hC,H⟩ := ih (F := Z →L[ℂ] F) hsu
    have hk := half_pos (sub_pos.mpr hu)
    refine ⟨C / ((R-u)/2),div_pos hC hk,?_⟩
    intro g M hM hg hm z hz
    have hgd : ContDiffOn ℂ ∞ (fderiv ℂ g) (ball 0 R) :=
      (complex_contDiff hg).fderiv_of_isOpen isOpen_ball (by simp)
    have hi := H (fderiv ℂ g) (M / ((R-u)/2)) (div_nonneg hM hk.le)
      ((hgd.differentiableOn (by simp)).mono (ball_subset_ball hu.le))
      (fun _ hz' => inner_cauchy hu hM hg hm hz') z hz
    let L := ContinuousLinearMap.restrictScalarsIsometry ℂ Z F ℝ ℝ
    have e : EqOn (fderiv ℝ g) (L ∘ fderiv ℂ g) (ball 0 R) :=
      fun _ hz' => (hg.differentiableAt (isOpen_ball.mem_nhds hz')).fderiv_restrictScalars ℝ
    have hr := ball_subset_ball hs.le hz
    rw [← norm_iteratedFDeriv_fderiv,← iteratedFDerivWithin_of_isOpen _ isOpen_ball hr,
      iteratedFDerivWithin_congr e hr,iteratedFDerivWithin_of_isOpen _ isOpen_ball hr,
      L.norm_iteratedFDeriv_comp_left ((hgd.restrict_scalars ℝ).contDiffAt
        (isOpen_ball.mem_nhds hr)) (mod_cast le_top)]
    exact hi.trans_eq (by ring)

end
end OnePatch.Midpoint

