import UniformTaylor

/-! Pass from a Banach-valued holomorphic function on a ball to a common
Taylor radius and smooth extension. Only complex differentiability on the
ball is needed for the initial contour shifts. -/
namespace OnePatch.Midpoint
open OnePatch.Physical.Geometry.Contour
open Filter Set MeasureTheory Metric
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 160000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  {m p : ℕ} {μ : Measure (Fin p → ℝ)} [IsProbabilityMeasure μ]
  {F : Space V → ℝ × V → ℂ}
  {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}

omit [CompleteSpace W] in
theorem analytic_control_ball_of_ball {w : (Fin p → ℂ) → W}
    {R : ℝ} (hR : 0 < R) (hw : DifferentiableOn ℂ w (ball 0 R)) (ρ : ℝ) :
    ∃ r R C : ℝ, 0 < r ∧ r * Real.exp ρ < R ∧ DifferentiableOn ℂ w (ball 0 R) ∧
      0 ≤ C ∧ ∀ z ∈ ball 0 R, ‖w z‖ ≤ C := by
  have hc := (hw.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).continuousAt
  have h : ∀ᶠ z in 𝓝 (0 : Fin p → ℂ), ‖w z‖ < ‖w 0‖ + 1 :=
    hc.norm.eventually (gt_mem_nhds (by linarith))
  obtain ⟨R,hR,hh⟩ := Metric.mem_nhds_iff.mp ((eventually_mem_set.mpr (ball_mem_nhds _ hR)).and h)
  refine ⟨R/2 / Real.exp ρ,R,‖w 0‖ + 1,by positivity,?_,
    fun _ hz => (hw.differentiableAt (isOpen_ball.mem_nhds (hh hz).1)).differentiableWithinAt,
    by positivity,fun _ hz => (hh hz).2.le⟩
  rw [div_mul_cancel₀ _ (Real.exp_pos _).ne']
  linarith

theorem common_angular_germ_of_ball {w : (Fin p → ℂ) → W}
    {u : (Fin m → ℝ) → (Fin p → ℝ) → ℂ}
    {R : ℝ} (hR : 0 < R) (hw : DifferentiableOn ℂ w (ball 0 R))
    (data : ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ c : Spectrum m p → ℂ, RealFourierData μ w u r c) :
    ∃ (v : Set (Fin p → ℂ)) (U : ((Fin m → ℝ) × (Fin p → ℂ)) → ℂ),
      IsOpen v ∧ 0 ∈ v ∧ ContDiffOn ℝ ∞ U (univ ×ˢ v) ∧
      (∀ x, ContDiffOn ℂ ∞ (fun z => U (x,z)) v) ∧
      (∀ᶠ y in 𝓝 (0 : Fin p → ℝ), realAngles y ∈ v ∧ ∀ x, U (x,realAngles y) = u x y) := by
  obtain ⟨a,R,C,ha,hR,hd,hc,hb⟩ := analytic_control_ball_of_ball hR hw 1
  have hs : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 a := Ioo_mem_nhdsGT ha
  obtain ⟨r,⟨hr,hr'⟩,c,h⟩ := (hs.and data).exists
  have hR' := lt_trans (mul_lt_mul_of_pos_right hr' (Real.exp_pos 1)) hR
  have hμ := periodic_slope_average hr zero_lt_one hR' hd hc hb h.shifted
  exact (hμ.control c h.smoothBase h.coefficient).slopeExtension hr u h.inversion

theorem common_angular_ball_of_ball {w : (Fin p → ℂ) → W}
    {u : (Fin m → ℝ) → (Fin p → ℝ) → ℂ}
    {R : ℝ} (hR : 0 < R) (hw : DifferentiableOn ℂ w (ball 0 R))
    (data : ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ c : Spectrum m p → ℂ, RealFourierData μ w u r c) :
    ∃ (R : ℝ) (U : ((Fin m → ℝ) × (Fin p → ℂ)) → ℂ), 0 < R ∧
      (∀ x, ∀ z ∈ Metric.ball 0 R, ContDiffAt ℝ ∞ U (x,z)) ∧
      (∀ x, ∀ z ∈ Metric.ball 0 R, DifferentiableAt ℂ (fun y => U (x,y)) z) ∧
      (∀ x, ∀ y ∈ Metric.ball 0 R, U (x,realAngles y) = u x y) := by
  obtain ⟨v,U,ho,hv,hu,hh,ht⟩ := common_angular_germ_of_ball hR hw data
  obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hv)
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp ht
  have hv' : Metric.ball (0 : Fin p → ℂ) (min a b) ⊆ v :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans ha'
  refine ⟨min a b,U,lt_min ha hb,?_,?_,?_⟩
  · intro x z hz
    exact hu.contDiffAt ((isOpen_univ.prod ho).mem_nhds ⟨mem_univ _,hv' hz⟩)
  · intro x z hz
    exact ((hh x).contDiffAt (ho.mem_nhds (hv' hz))).differentiableAt (by simp)
  intro x y hy
  exact (hb' (Metric.ball_subset_ball (min_le_right _ _) hy)).2 x

theorem common_angular_extension_of_ball {w : (Fin p → ℂ) → W}
    {u : (Fin m → ℝ) → (Fin p → ℝ) → ℂ}
    {R : ℝ} (hR : 0 < R) (hw : DifferentiableOn ℂ w (ball 0 R))
    (data : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ c : Spectrum m p → ℂ, RealFourierData μ w u t c)
    (A : Space V →L[ℝ] (Fin m → ℝ)) (B : (ℝ × V) →L[ℝ] (Fin p → ℝ))
    (hB : ‖B‖ ≤ 1) {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hs : ∀ x ∈ ball 0 r, HasFPowerSeriesOnBall (F x) (P x) 0 (ENNReal.ofReal a))
    (he : ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 a, u (A x) (B y) = F x y) :
    ∃ (ρ : ℝ) (G : Space V × (Fin p → ℂ) → ℂ), 0 < ρ ∧ ρ ≤ a ∧
      ∀ T : ℝ, 8 / ρ ≤ T → Extension T ρ (min r 1) F P (chartSlope B) G := by
  obtain ⟨R,U,hR,hu,hh,ht⟩ := common_angular_ball_of_ball hR hw data
  let ρ := min R a
  have hp : 0 < ρ := lt_min hR ha
  have hm : ρ ≤ R := min_le_left _ _
  have hn : ρ ≤ a := min_le_right _ _
  have hx' : ball (0 : Space V) (min r 1) ⊆ ball 0 r :=
    ball_subset_ball (min_le_left _ _)
  refine ⟨ρ,fun y => U (A y.1,y.2),hp,hn,fun T hT => ?_⟩
  have hT' : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hmargin : (T/4)⁻¹ < ρ := by
    have hh' := (div_le_iff₀ hp).mp hT
    rw [inv_eq_one_div, div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨hT',hmargin,lt_min hr zero_lt_one,min_le_right _ _,chartSlope_norm hB,
    fun x hx => (hs x (hx' hx)).mono (ENNReal.ofReal_pos.mpr hp) (ENNReal.ofReal_le_ofReal hn),
    ?_,?_,?_⟩
  · intro x _ z hz
    have hd : ContDiffAt ℝ ∞
        (fun y : Space V × (Fin p → ℂ) => (A y.1,y.2)) (x,z) :=
      (A.contDiff.contDiffAt.comp (x,z) contDiffAt_fst).prodMk contDiffAt_snd
    exact (hu (A x) z (ball_subset_ball hm hz)).comp (x,z) hd
  · intro x _ z hz
    exact hh (A x) z (ball_subset_ball hm hz)
  intro x hx y hy
  have hy' : B y ∈ ball 0 R := by
    rw [mem_ball,dist_zero_right] at hy ⊢
    exact (B.le_opNorm y).trans_lt
      ((mul_le_of_le_one_left (norm_nonneg _) hB).trans_lt (hy.trans_le hm))
  exact (ht (A x) (B y) hy').trans (he x (hx' hx) y (ball_subset_ball hn hy))

theorem uniform_extension_of_ball {w : (Fin p → ℂ) → W}
    {u : (Fin m → ℝ) → (Fin p → ℝ) → ℂ}
    {R : ℝ} (hR : 0 < R) (hw : DifferentiableOn ℂ w (ball 0 R))
    (data : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ c : Spectrum m p → ℂ, RealFourierData μ w u t c)
    (A : Space V →L[ℝ] (Fin m → ℝ)) (B : (ℝ × V) →L[ℝ] (Fin p → ℝ))
    (hB : ‖B‖ ≤ 1) {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (he : ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 a, u (A x) (B y) = F x y) :
    ∃ (ρ : ℝ) (P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ)
      (G : Space V × (Fin p → ℂ) → ℂ), 0 < ρ ∧ ρ ≤ a ∧
      ∀ T : ℝ, 8 / ρ ≤ T → Extension T ρ (min r 1) F P (chartSlope B) G := by
  obtain ⟨b,R',C,hb,hRb,hd,hc,hbound⟩ := analytic_control_ball_of_ball hR hw 1
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 b := Ioo_mem_nhdsGT hb
  obtain ⟨t,⟨ht,ht'⟩,c,h⟩ := (hs.and data).exists
  have hR' := lt_trans (mul_lt_mul_of_pos_right ht' (Real.exp_pos 1)) hRb
  have hμ := periodic_slope_average ht zero_lt_one hR' hd hc hbound h.shifted
  have hF := hμ.control c h.smoothBase h.coefficient
  have hg : AnalyticAt ℂ (sumAngles c) 0 :=
    normal_exponential (fun q : Spectrum m p => angularPhase q.2) (osc c)
      (by norm_num : 0 < (1:ℝ)/4) hF.normal
  obtain ⟨d,P,hd',hda,hP⟩ := common_angular_series ht hg
    (fun x θ => hF.on_real θ x _ (h.inversion x θ)) A B ha he
  obtain ⟨ρ,G,hρ,hρ',hG⟩ := common_angular_extension_of_ball hR hw data A B hB hr hd' hP
    (fun x hx y hy => he x hx y (ball_subset_ball hda hy))
  exact ⟨ρ,P,G,hρ,hρ'.trans hda,hG⟩


end
end OnePatch.Midpoint
