import AngleExtension
/-! Common Taylor radius from a single analytic germ with values in bounded
continuous functions on the base. Evaluation at real base points comes last. -/

namespace OnePatch.Physical.Geometry.Contour
open Filter Set
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

open Metric
open scoped BoundedContinuousFunction

private theorem local_inverse_sine_zero {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    ∃ (u : Set ℂ) (g : ℂ → ℂ), g 0 = 0 ∧ IsOpen u ∧ (0 : ℂ) ∈ u ∧ ContDiffOn ℂ ∞ g u ∧
      (∀ z ∈ u, |(g z).im| < ρ/4) ∧
      (∀ᶠ y : ℝ in 𝓝 0, ∃ θ : ℝ, r * Real.sin θ = y ∧ g y = θ) := by
  let f : ℂ → ℂ := fun z => r * Complex.sin z
  have hf : HasStrictDerivAt f (r : ℂ) 0 := by
    simpa using (Complex.hasStrictDerivAt_sin 0).const_mul (r : ℂ)
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h := hf.hasStrictFDerivAt_equiv hr'
  let e := h.toPartialHomeomorph f
  have he : (0 : ℂ) ∈ e.source := h.mem_toPartialHomeomorph_source
  have he0 : e 0 = 0 := by change f 0 = 0; simp [f]
  have hs : e.symm 0 = 0 := by simpa only [he0] using e.left_inv he
  have ht : (0 : ℂ) ∈ e.target := he0 ▸ e.map_source he
  have hcont : ContinuousAt e.symm 0 := e.symm.continuousAt ht
  have ha : ∀ᶠ z in 𝓝 (0 : ℂ), |(e.symm z).im| < ρ/4 :=
    (Complex.continuous_im.continuousAt.comp hcont).abs.eventually
      (gt_mem_nhds (by simp [hs]; positivity))
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ), Complex.cos (e.symm z) ≠ 0 :=
    (Complex.continuous_cos.continuousAt.comp hcont).eventually_ne (by simp [hs])
  obtain ⟨u,hu,ho,h0⟩ := _root_.mem_nhds_iff.mp
    ((e.open_target.eventually_mem ht).and (ha.and hb))
  refine ⟨u,e.symm,hs,ho,h0,DifferentiableOn.contDiffOn ?_ ho,
    fun _ hz => (hu hz).2.1,?_⟩
  · intro z hz
    have hd : HasStrictDerivAt e ((r : ℂ) * Complex.cos (e.symm z)) (e.symm z) :=
      (Complex.hasStrictDerivAt_sin _).const_mul (r : ℂ)
    exact (e.hasStrictDerivAt_symm (hu hz).1 (mul_ne_zero hr' (hu hz).2.2) hd).hasDerivAt
      |>.differentiableAt.differentiableWithinAt
  have hm : map (fun t : ℝ => r * Real.sin t) (𝓝 0) = 𝓝 0 := by
    simpa using ((Real.hasStrictDerivAt_sin 0).const_mul r).map_nhds_eq (by simp [hr.ne'])
  rw [← hm,eventually_map]
  have ha' : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) ∈ e.source :=
    Complex.continuous_ofReal.continuousAt.eventually
      (e.open_source.eventually_mem (by simpa using he))
  filter_upwards [ha'] with t ht'
  refine ⟨t,rfl,?_⟩
  rw [Complex.ofReal_mul,Complex.ofReal_sin]
  exact e.left_inv ht'


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {m p : ℕ} {F : Space V → ℝ × V → ℂ}

theorem common_angular_series
    {g : (Fin p → ℂ) → ((Fin m → ℝ) →ᵇ ℂ)}
    {u : (Fin m → ℝ) → (Fin p → ℝ) → ℂ}
    {t : ℝ} (ht : 0 < t) (hg : AnalyticAt ℂ g 0)
    (hreal : ∀ x θ, g (realAngles θ) x = u x (fun i => t * Real.sin (θ i)))
    (A : Space V →L[ℝ] (Fin m → ℝ)) (B : (ℝ × V) →L[ℝ] (Fin p → ℝ))
    {r a : ℝ} (ha : 0 < a)
    (he : ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 a, u (A x) (B y) = F x y) :
    ∃ (b : ℝ) (P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ),
      0 < b ∧ b ≤ a ∧ ∀ x ∈ ball 0 r,
        HasFPowerSeriesOnBall (F x) (P x) 0 (ENNReal.ofReal b) := by
  obtain ⟨v,h,h0,ho,hv,hd,_,htheta⟩ := local_inverse_sine_zero ht zero_lt_one
  have hh : AnalyticAt ℂ h 0 :=
    (hd.differentiableOn (by simp)).analyticAt (ho.mem_nhds hv)
  let H : (Fin p → ℂ) → (Fin p → ℂ) := fun z i => h (z i)
  have hH : AnalyticAt ℂ H 0 := by
    refine AnalyticAt.pi (f := fun (i : Fin p) (z : Fin p → ℂ) => h (z i)) ?_
    intro i
    exact hh.comp_of_eq' ((ContinuousLinearMap.proj i :
      (Fin p → ℂ) →L[ℂ] ℂ).analyticAt 0) rfl
  have hG := hg.comp_of_eq hH (funext fun _ => h0)
  have hB := (hG.restrictScalars (𝕜 := ℝ)).comp_of_eq
    ((chartSlope B).analyticAt 0) (map_zero _)
  obtain ⟨q,R,hq⟩ := hB
  obtain ⟨d,hd',hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hq.r_pos
  have hdp : 0 < (d : ℝ) := mod_cast hd'
  have hne : ∀ᶠ y in 𝓝 (0 : ℝ × V), ∀ i, ∃ θ : ℝ,
      t * Real.sin θ = B y i ∧ h (B y i) = θ := by
    refine eventually_all.mpr fun i => ?_
    have hh' : Tendsto (fun y => B y i) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_apply i).comp B.continuous).tendsto 0
    exact hh'.eventually (p := fun s : ℝ => ∃ θ : ℝ, t * Real.sin θ = s ∧ h s = θ) htheta
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp hne
  let b := min a (min ε (d : ℝ))
  have hb : 0 < b := lt_min ha (lt_min hε hdp)
  have hb' : ENNReal.ofReal b ≤ R := by
    have hle : b ≤ (d : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
    exact (ENNReal.ofReal_le_ofReal hle).trans (by simpa using hr.le)
  let ev := fun x : Space V => BoundedContinuousFunction.evalCLM ℝ (A x)
      (β := ℂ)
  refine ⟨b,fun x => (ev x).compFormalMultilinearSeries q,hb,min_le_left _ _,?_⟩
  intro x hx
  apply ((ev x).comp_hasFPowerSeriesOnBall
    (hq.mono (ENNReal.ofReal_pos.mpr hb) hb')).congr
  intro y hy
  rw [EMetric.mem_ball,edist_lt_ofReal] at hy
  have hy' : y ∈ ball 0 b := hy
  choose θ hθ hθ' using
    (hε' (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy'))
  have hme : H (chartSlope B y) = realAngles θ := funext hθ'
  change g (H (chartSlope B y)) (A x) = F x y
  rw [hme,hreal,show (fun i => t * Real.sin (θ i)) = B y from funext hθ]
  exact he x hx y (Metric.ball_subset_ball (min_le_left _ _) hy')

end
end OnePatch.Physical.Geometry.Contour
