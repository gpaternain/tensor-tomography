import JTarget
import RChartFourier

/-! Transport of a uniform real Taylor radius through a contractive linear
slope chart. All dependence on the base chart is local. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Function Module Real Metric
open OnePatch.Physical.Geometry.Contour
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6500

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] {p : ℕ}

theorem chart_ball {B : Y →L[ℝ] X} (hB : ‖B‖ ≤ 1) {r : ℝ} {y : Y}
    (hy : y ∈ ball 0 r) : B y ∈ ball 0 r := by
  rw [mem_ball,dist_zero_right] at hy ⊢
  exact (B.le_opNorm y).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg _) hB).trans_lt hy)

theorem chart_series {B : Y →L[ℝ] X} (hB : ‖B‖ ≤ 1) {f : X → ℂ}
    {P : FormalMultilinearSeries ℝ X ℂ} {r : ℝ}
    (h : HasFPowerSeriesOnBall f P 0 (ENNReal.ofReal r)) :
    HasFPowerSeriesOnBall (f ∘ B) (P.compContinuousLinearMap B) 0 (ENNReal.ofReal r) := by
  refine ⟨h.r_le.trans (FormalMultilinearSeries.radius_le_of_le ?_),h.r_pos,?_⟩
  · intro n
    refine ((P n).norm_compContinuousLinearMap_le (fun _ : Fin n => B)).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hB)
  · intro y hy
    have hy' : B y ∈ EMetric.ball 0 (ENNReal.ofReal r) := by
      rw [EMetric.mem_ball,edist_lt_ofReal] at hy ⊢
      exact chart_ball hB hy
    rw [zero_add]
    simpa only [zero_add] using h.hasSum hy'

/-- Real Taylor and complex smooth data may be constructed independently.
The two given real neighbourhoods need only overlap near the origin. -/
theorem chart_extension {F : Space Z → ℝ × Z → ℂ} {u : X × (Fin p → ℝ) → ℂ}
    (h : Joint u) {d : ℝ} {P : X → FormalMultilinearSeries ℝ (Fin p → ℝ) ℂ}
    (hd : 0 < d) (hs : ∀ x ∈ ball 0 d,
      HasFPowerSeriesOnBall (fun y => u (x,y)) (P x) 0 (ENNReal.ofReal d))
    (A : Space Z →L[ℝ] X) (B : (ℝ × Z) →L[ℝ] (Fin p → ℝ)) (hB : ‖B‖ ≤ 1)
    {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (he : ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 a, u (A x,B y) = F x y) :
    ∃ (ρ s : ℝ) (G : Space Z × (Fin p → ℂ) → ℂ), 0 < ρ ∧ 0 < s ∧ s ≤ r ∧ ρ ≤ a ∧
      ∀ T : ℝ, 8 / ρ ≤ T → Extension T ρ s F
        (fun x => (P (A x)).compContinuousLinearMap B) (chartSlope B) G := by
  obtain ⟨W,R,hR,hW,hhol,hreal⟩ := h
  let ρ := min d (min a R)
  have hp : 0 < ρ := lt_min hd (lt_min ha hR)
  have hpd : ρ ≤ d := min_le_left _ _
  have hpa : ρ ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hpR : ρ ≤ R := (min_le_right _ _).trans (min_le_right _ _)
  have ht : Tendsto A (𝓝 0) (𝓝 0) := by simpa only [map_zero] using A.continuous.tendsto 0
  have hn : A ⁻¹' ball 0 ρ ∈ 𝓝 (0 : Space Z) := ht (ball_mem_nhds _ hp)
  obtain ⟨b,hb,hm⟩ := Metric.mem_nhds_iff.mp hn
  let s := min b (min r 1)
  have hpos : 0 < s := lt_min hb (lt_min hr one_pos)
  have hsr : s ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hs1 : s ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hA : ∀ x ∈ ball (0 : Space Z) s, A x ∈ ball 0 ρ :=
    fun _ hx => hm (ball_subset_ball (min_le_left _ _) hx)
  refine ⟨ρ,s,fun z => W (A z.1,z.2),hp,hpos,hsr,hpa,fun T hT => ?_⟩
  have hT' : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hmargin : (T/4)⁻¹ < ρ := by
    have hh' := (div_le_iff₀ hp).mp hT
    rw [inv_eq_one_div, div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨hT',hmargin,hpos,hs1,chartSlope_norm hB,?_,?_,?_,?_⟩
  · intro x hx
    have hax := hs (A x) (ball_subset_ball hpd (hA x hx))
    apply (chart_series hB (hax.mono (ENNReal.ofReal_pos.mpr hp)
      (ENNReal.ofReal_le_ofReal hpd))).congr
    intro y hy
    rw [EMetric.mem_ball,edist_lt_ofReal] at hy
    exact he x (ball_subset_ball hsr hx) y (ball_subset_ball hpa hy)
  · intro x hx z hz
    have hcomp : ContDiffAt ℝ ∞ (fun y : Space Z × (Fin p → ℂ) => (A y.1,y.2)) (x,z) :=
      (A.contDiff.contDiffAt.comp (x,z) contDiffAt_fst).prodMk contDiffAt_snd
    exact (hW _ (ball_subset_ball hpR (hA x hx)) z (ball_subset_ball hpR hz)).comp (x,z) hcomp
  · intro x hx z hz
    exact (hhol _ (ball_subset_ball hpR (hA x hx))).differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball hpR hz))
  · intro x hx y hy
    exact (hreal (A x) (ball_subset_ball hpR (hA x hx))
      (B y) (chart_ball hB (ball_subset_ball hpR hy))).trans
        (he x (ball_subset_ball hsr hx) y (ball_subset_ball hpa hy))

end
end OnePatch.Midpoint
