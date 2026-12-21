import JMixedCauchy
namespace OnePatch.Midpoint
open Filter Set Metric Complex MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5800
variable {Z F : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- On a ball on which the derivative is bounded, an integral of translates
against a continuous weight is complex differentiable. -/
private theorem smooth_translate {g : Z → F} {R d C : ℝ} (hd : d < R)
    (hg : DifferentiableOn ℂ g (ball 0 R))
    (hb : ∀ z ∈ ball 0 d, ‖fderiv ℂ g z‖ ≤ C)
    (w : Z) {s : ℝ} (hs : 0 < s) (φ : ℝ → ℂ) (hφ : Continuous φ)
    (b : ℝ → Z) (h : Continuous b)
    (hm : ∀ t : ℝ, ∀ x ∈ ball w s, x + b t ∈ ball 0 d) :
    DifferentiableAt ℂ (fun x => ∫ t in Icc 0 (2 * Real.pi), φ t • g (x + b t)) w := by
  letI : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  letI : MeasurableSpace Z := borel Z
  haveI : BorelSpace Z := ⟨rfl⟩
  haveI := FiniteDimensional.complete ℂ F
  haveI := FiniteDimensional.proper ℂ (Z →L[ℂ] F)
  let K := Icc 0 (2 * Real.pi)
  let A (x : Z) (t : ℝ) := φ t • g (x + b t)
  let D (x : Z) (t : ℝ) := φ t • fderiv ℂ g (x + b t)
  have hc (x : Z) (hx : x ∈ ball w s) : Continuous (A x) := hφ.smul
    (hg.continuousOn.comp_continuous (continuous_const.add h)
      (fun t => ball_subset_ball hd.le (hm t x hx)))
  have hD : AEStronglyMeasurable (D w) (volume.restrict K) :=
    hφ.aestronglyMeasurable.smul ((measurable_fderiv ℂ g).comp
      (continuous_const.add h).measurable).aestronglyMeasurable
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (F := A) (F' := D)
    (bound := fun t => ‖φ t‖ * C) hs ?_ ?_ hD ?_ ?_ ?_).differentiableAt
  · filter_upwards [ball_mem_nhds w hs] with x hx
    exact (hc x hx).aestronglyMeasurable
  · exact (hc w (mem_ball_self hs)).continuousOn.integrableOn_compact isCompact_Icc
  · refine ae_of_all _ fun t x hx => ?_
    unfold D
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hb _ (hm t x hx)) (norm_nonneg _))
  · exact (hφ.norm.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  · refine ae_of_all _ fun t x hx => ?_
    have hgd := hg.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hd.le (hm t x hx)))
    have htr : HasFDerivAt (fun y => y + b t) (ContinuousLinearMap.id ℂ Z) x :=
      (hasFDerivAt_id (𝕜 := ℂ) x).add_const (b t)
    exact (hgd.hasFDerivAt.comp x htr).const_smul (φ t)

theorem derivative_smooth_on {g : Z → F} {R : ℝ} (hg : DifferentiableOn ℂ g (ball 0 R))
    (v : Z) :
    DifferentiableOn ℂ (fun x => fderiv ℂ g x v) (ball 0 R) := by
  haveI := FiniteDimensional.proper ℂ Z
  intro x hx
  apply DifferentiableAt.differentiableWithinAt
  rw [mem_ball_zero_iff] at hx
  let s := (R - ‖x‖)/4
  have hs : 0 < s := by unfold s; linarith
  let d := ‖x‖ + 2*s
  have hd : d < R := by unfold d s; linarith
  let u := (d + R)/2
  have hu : u < R := by
    unfold u
    exact (div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by rw [mul_two]; exact add_lt_add_of_lt_of_le hd le_rfl)
  have hdu : d < u := by
    unfold u
    exact (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by rw [mul_two]; exact add_lt_add_of_le_of_lt le_rfl hd)
  have hcu := hg.continuousOn.mono (closedBall_subset_ball hu)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:Z) u).exists_bound_of_continuousOn hcu
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self
    (by have hp : 0 < d := by unfold d; positivity
        exact (hp.trans hdu).le)))
  let r := s / (1 + ‖v‖)
  have hr : 0 < r := by unfold r; positivity
  have he : r * ‖v‖ < s := by
    unfold r
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith
  let b := fun t => circleMap 0 r t • v
  let φ := fun t => circleMap 0 r t * I * circleMap 0 r t ^ (-2:ℤ)
  have hb : Continuous b := (continuous_circleMap _ _).smul continuous_const
  have hφ : Continuous φ := ((continuous_circleMap _ _).mul continuous_const).mul
    ((continuous_circleMap _ _).zpow₀ _ fun _ => Or.inl (circleMap_ne_center hr.ne'))
  have hi (w) (hw : w ∈ ball x s) : ‖w‖ + r * ‖v‖ < d := by
    have h := norm_sub_norm_le w x
    rw [mem_ball,dist_eq_norm] at hw
    unfold d
    linarith
  have hm (t : ℝ) (w) (hw : w ∈ ball x s) : w + b t ∈ ball 0 d := by
    rw [mem_ball_zero_iff]
    refine (norm_add_le _ _).trans_lt ?_
    unfold b
    rw [norm_smul,norm_circleMap_zero,abs_of_pos hr]
    exact hi w hw
  have hb' : ∀ z ∈ ball 0 d, ‖fderiv ℂ g z‖ ≤ M / ((u-d)/2) :=
    fun _ hz => inner_cauchy hdu hM0 (hg.mono (ball_subset_ball hu.le))
      (fun _ hz' => hM _ (ball_subset_closedBall hz')) hz
  have h := smooth_translate hd hg hb' x hs φ hφ b hb hm
  apply (h.const_smul (2 * (Real.pi : ℂ) * I)⁻¹).congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds x hs] with w hw
  exact line_derivative hg w v hr ((hi w hw).trans hd)

theorem complex_contDiff {g : Z → F} {R : ℝ} (hg : DifferentiableOn ℂ g (ball 0 R)) :
    ContDiffOn ℂ ∞ g (ball 0 R) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing g with
  | zero => simpa only [Nat.cast_zero,contDiffOn_zero] using hg.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ]
    refine contDiffOn_succ_of_fderiv_apply hg (by simp) fun v => ?_
    refine (ih (derivative_smooth_on hg v)).congr ?_
    intro x hx
    rw [fderivWithin_of_isOpen isOpen_ball hx]

variable [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z]

theorem complex_smooth {g : Z → ℂ} {R : ℝ} (hg : DifferentiableOn ℂ g (ball 0 R))
    {z : Z} (hz : z ∈ ball 0 R) : ContDiffAt ℝ ∞ g z :=
  ((complex_contDiff hg).restrict_scalars ℝ).contDiffAt (isOpen_ball.mem_nhds hz)

end
end OnePatch.Midpoint

