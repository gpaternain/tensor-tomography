import AnglePeriodic
/-! A common angular neighbourhood from Banach-valued analyticity and real Fourier data.
In the intended application the Banach space is the base L² space and the
real Fourier data come from the localized function on a base torus.
The inputs below concern real arguments only. -/

namespace OnePatch.Physical.Geometry.Contour
open Filter Set
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

open MeasureTheory
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  {m p : ℕ} {μ : Measure (Fin p → ℝ)} [IsProbabilityMeasure μ]

structure RealFourierData (μ : Measure (Fin p → ℝ)) (w : (Fin p → ℂ) → W)
    (u : (Fin m → ℝ) → (Fin p → ℝ) → ℂ) (r : ℝ) (c : Spectrum m p → ℂ) : Prop where
  shifted : ∀ (k : Frequencies p) (t : ℝ),
    (∫ x, angularIntegrand (w ∘ sineAngles r) k (realShift k t x) ∂μ) =
      angularCoefficient μ (w ∘ sineAngles r) k
  coefficient : ∀ q, ‖c q‖ ≤ ‖angularCoefficient μ (w ∘ sineAngles r) q.2‖
  smoothBase : ∀ j : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ q, ‖c q‖ * baseWeight q.1 ^ j ≤ D
  inversion : ∀ x θ, HasSum (fun q => Complex.exp (jointPhase q (x, realAngles θ)) • c q)
    (u x (fun i => r * Real.sin (θ i)))

theorem common_angular_germ {w : (Fin p → ℂ) → W}
    {u : (Fin m → ℝ) → (Fin p → ℝ) → ℂ} (hw : AnalyticAt ℂ w 0)
    (data : ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ c : Spectrum m p → ℂ, RealFourierData μ w u r c) :
    ∃ (v : Set (Fin p → ℂ)) (U : ((Fin m → ℝ) × (Fin p → ℂ)) → ℂ),
      IsOpen v ∧ 0 ∈ v ∧ ContDiffOn ℝ ∞ U (univ ×ˢ v) ∧
      (∀ x, ContDiffOn ℂ ∞ (fun z => U (x,z)) v) ∧
      (∀ᶠ y in 𝓝 (0 : Fin p → ℝ), realAngles y ∈ v ∧ ∀ x, U (x,realAngles y) = u x y) := by
  obtain ⟨a,R,C,ha,hR,hd,hc,hb⟩ := analytic_control_ball hw 1
  have hs : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 a := Ioo_mem_nhdsGT ha
  obtain ⟨r,⟨hr,hr'⟩,c,h⟩ := (hs.and data).exists
  have hR' := lt_trans (mul_lt_mul_of_pos_right hr' (Real.exp_pos 1)) hR
  have hμ := periodic_slope_average hr zero_lt_one hR' hd hc hb h.shifted
  exact (hμ.control c h.smoothBase h.coefficient).slopeExtension hr u h.inversion

theorem common_angular_ball {w : (Fin p → ℂ) → W}
    {u : (Fin m → ℝ) → (Fin p → ℝ) → ℂ} (hw : AnalyticAt ℂ w 0)
    (data : ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ c : Spectrum m p → ℂ, RealFourierData μ w u r c) :
    ∃ (R : ℝ) (U : ((Fin m → ℝ) × (Fin p → ℂ)) → ℂ), 0 < R ∧
      (∀ x, ∀ z ∈ Metric.ball 0 R, ContDiffAt ℝ ∞ U (x,z)) ∧
      (∀ x, ∀ z ∈ Metric.ball 0 R, DifferentiableAt ℂ (fun y => U (x,y)) z) ∧
      (∀ x, ∀ y ∈ Metric.ball 0 R, U (x,realAngles y) = u x y) := by
  obtain ⟨v,U,ho,hv,hu,hh,ht⟩ := common_angular_germ hw data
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

end
end OnePatch.Physical.Geometry.Contour
