import JCompare
import JUnique
import JTarget

/-! Identification with the original L² family for *complex* parameters. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Function Module Metric Real OnePatch.Physical.Geometry.Contour
open scoped ContDiff Topology FourierTransform RealInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6800
variable {p : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {r : ℝ} {W : X × (Fin p → ℂ) → ℂ}
    {V : (Fin p → ℂ) → Lp ℂ 2 μ}


theorem representative_ae [IsLocallyFiniteMeasure μ] (hr : 0 < r)
    (hd : DifferentiableOn ℂ V (ball 0 r))
    (hc : ∀ y ∈ ball 0 r, ∀ z ∈ ball 0 r, ContDiffAt ℝ ∞ W (y,z))
    (hh : ∀ y ∈ ball 0 r, DifferentiableOn ℂ (fun z => W (y,z)) (ball 0 r))
    (hv : ∀ x ∈ ball (0:Fin p → ℝ) r, ∀ᵐ y ∂μ, y ∈ ball 0 r →
      V (realAngles x) y = W (y,realAngles x)) :
    ∀ z ∈ ball 0 (r/2/2/16), ∀ᵐ y ∂μ, y ∈ ball 0 (r/2) → V z y = W (y,z) := by
  haveI := FiniteDimensional.proper ℝ X
  let K := closedBall (0:X) (r/2)
  have hk : IsCompact K := isCompact_closedBall _ _
  have hsub : K ⊆ ball 0 r := closedBall_subset_ball (half_lt_self hr)
  intro z hz
  have hz' : z ∈ ball 0 r := ball_subset_ball (by linarith) hz
  have hcont : ContinuousOn (fun y => W (y,z)) K := fun y hy =>
    ((hc y (hsub hy) z hz').continuousAt.comp (f := fun t : X => (t,z)) (x := y)
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have ha : (V z : X → ℂ) =ᵐ[μ.restrict K] fun y => W (y,z) := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (lp2_local hk.measure_lt_top (V z))
      (hcont.integrableOn_compact hk)
    intro s hs hf
    rw [Measure.restrict_restrict hs]
    rw [Measure.restrict_apply hs] at hf
    have ht := representative_test hr hd hc hh (hs.inter hk.measurableSet) hf Set.inter_subset_right
    apply sub_eq_zero.mp
    refine vanish_real (half_pos (half_pos hr)) ht ?_ z hz
    intro x hx
    apply sub_eq_zero.mpr
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hs.inter hk.measurableSet),
      ae_restrict_of_ae (hv x (ball_subset_ball (by linarith) hx))] with y hy he
    exact he (hsub hy.2)
  filter_upwards [(ae_restrict_iff' hk.measurableSet).mp ha] with y hy
  exact fun hy' => hy (ball_subset_closedBall hy')

theorem Joint.representative [IsLocallyFiniteMeasure μ] {u : X × (Fin p → ℝ) → ℂ}
    {b R : ℝ} (hj : Joint u) (hb : 0 < b) (hR : 0 < R)
    (hd : DifferentiableOn ℂ V (ball 0 R))
    (hv : ∀ᶠ x : Fin p → ℝ in 𝓝 0, ∀ᵐ y ∂μ, y ∈ ball 0 b →
      V (realAngles x) y = u (y,x)) :
    ∃ (W : X × (Fin p → ℂ) → ℂ) (d : ℝ), 0 < d ∧
      (∀ y ∈ ball 0 d, ∀ z ∈ ball 0 d, ContDiffAt ℝ ∞ W (y,z)) ∧
      (∀ y ∈ ball 0 d, DifferentiableOn ℂ (fun z => W (y,z)) (ball 0 d)) ∧
      (∀ y ∈ ball 0 d, ∀ x ∈ ball 0 d, W (y,realAngles x) = u (y,x)) ∧
      ∀ z ∈ ball 0 d, ∀ᵐ y ∂μ, y ∈ ball 0 d → V z y = W (y,z) := by
  obtain ⟨W,a,ha,hc,hh,he⟩ := hj
  obtain ⟨s,hs,hs'⟩ := Metric.mem_nhds_iff.mp hv
  let t := min (min a R) (min s b)
  have ht : 0 < t := lt_min (lt_min ha hR) (lt_min hs hb)
  have hta : t ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have htr : t ≤ R := (min_le_left _ _).trans (min_le_right _ _)
  have hts : t ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have htb : t ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  let d := t/2/2/16
  have hda : d ≤ a := (show d ≤ t by unfold d; linarith).trans hta
  refine ⟨W,d,by unfold d; positivity,fun y hy z hz =>
    hc y (ball_subset_ball hda hy) z (ball_subset_ball hda hz),
    fun y hy => (hh y (ball_subset_ball hda hy)).mono (ball_subset_ball hda),
    fun y hy x hx => he y (ball_subset_ball hda hy) x (ball_subset_ball hda hx),?_⟩
  have ht' : ∀ x ∈ ball (0:Fin p → ℝ) t, ∀ᵐ y ∂μ, y ∈ ball 0 t →
      V (realAngles x) y = W (y,realAngles x) := by
    intro x hx
    filter_upwards [hs' (ball_subset_ball hts hx)] with y hy
    exact fun h => (hy (ball_subset_ball htb h)).trans
      (he y (ball_subset_ball hta h) x (ball_subset_ball hta hx)).symm
  have h := representative_ae ht (hd.mono (ball_subset_ball htr))
    (fun y hy z hz => hc y (ball_subset_ball hta hy) z (ball_subset_ball hta hz))
    (fun y hy => (hh y (ball_subset_ball hta hy)).mono (ball_subset_ball hta)) ht'
  intro z hz
  filter_upwards [h z hz] with y hy
  exact fun h' => hy (ball_subset_ball (show d ≤ t/2 by unfold d; linarith) h')

end
end OnePatch.Midpoint
