import SISolve

namespace OnePatch.Physical.Geometry.Contour.Glancing
open Set Filter Topology Function Metric
open scoped ContDiff NNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Smooth global flow for an autonomous compactly supported field. A time
cutoff is removed by uniqueness on each bounded open time interval. -/
theorem autonomous [CompleteSpace Y] (G : Y → Y) (hs : ContDiff ℝ ∞ G)
    (hk : HasCompactSupport G) :
    ∃ φ : ℝ × Y → Y, ContDiff ℝ ∞ φ ∧ (∀ z, φ (0,z) = z) ∧
      ∀ z t, HasDerivAt (fun r => φ (r,z)) (G (φ (t,z))) t := by
  let b : ℝ → ContDiffBump (0:ℝ) := fun T =>
    ⟨|T|+1,|T|+2,by positivity,by linarith⟩
  let F := fun (T : ℝ) (z : ℝ × Y) => b T z.1 • G z.2
  have hF (T : ℝ) : ContDiff ℝ ∞ (F T) :=
    ((b T).contDiff.comp contDiff_fst).smul (hs.comp contDiff_snd)
  have hK (T : ℝ) : HasCompactSupport (F T) := by
    have hb : IsCompact (tsupport (b T)) := (b T).hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact (hb.prod hk) ?_
    rintro ⟨s,z⟩ h
    exact ⟨subset_tsupport _ (show b T s ≠ 0 from fun he => h (by simp [F,he])),
      subset_tsupport _ (show G z ≠ 0 from fun he => h (by simp [F,he]))⟩
  choose Φ hΦ h0 hd using fun T => smooth_ivp Y (F T) (hF T) (hK T)
  let ψ := fun (T : ℝ) (p : ℝ × Y) => Φ T (0,p)
  have hψ (T : ℝ) : ContDiff ℝ ∞ (ψ T) := (hΦ T).comp (contDiff_const.prodMk contDiff_id)
  have ode (T : ℝ) (z : Y) (r : ℝ) (hr : |r| < |T|+1) :
      HasDerivAt (fun s => ψ T (s,z)) (G (ψ T (r,z))) r := by
    have h := hd T 0 z r
    have h1 : b T r = 1 :=
      (b T).one_of_mem_closedBall (by
        rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
        exact hr.le)
    simp only [F,h1,one_smul] at h
    exact h
  have hG := contDiff_infty_iff_fderiv.mp hs
  obtain ⟨C,hC⟩ := hG.2.continuous.bounded_above_of_compact_support (hk.fderiv ℝ)
  have hl : LipschitzWith C.toNNReal G :=
    lipschitzWith_of_nnnorm_fderiv_le hG.1 fun x =>
      show ‖fderiv ℝ G x‖ ≤ (C.toNNReal:ℝ) from (hC x).trans (Real.le_coe_toNNReal _)
  let φ := fun p : ℝ × Y => ψ p.1 p
  have he (T r : ℝ) (hr : |r| < |T|+1) (z : Y) : φ (r,z) = ψ T (r,z) := by
    let d := min (|r|+1) (|T|+1)
    have hr' : |r| < d := lt_min (lt_add_one _) hr
    have hpos := lt_of_le_of_lt (abs_nonneg _) hr'
    have h := ODE_solution_unique_of_mem_Ioo
      (a := -d) (b := d) (t₀ := 0) (v := fun _ => G) (s := fun _ => univ)
      (f := fun u => ψ r (u,z)) (g := fun u => ψ T (u,z))
      (fun _ _ => hl.lipschitzOnWith) (by rw [mem_Ioo,← abs_lt,abs_zero]; exact hpos)
      (fun u hu => ⟨ode r z u ((abs_lt.mpr hu).trans_le (min_le_left _ _)),mem_univ _⟩)
      (fun u hu => ⟨ode T z u ((abs_lt.mpr hu).trans_le (min_le_right _ _)),mem_univ _⟩)
      ((h0 r 0 z).trans (h0 T 0 z).symm)
    exact h (abs_lt.mp hr')
  refine ⟨φ,contDiff_iff_contDiffAt.mpr ?_,h0 0 0,?_⟩
  · intro p
    refine (hψ p.1).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_fst.abs.tendsto p).eventually (gt_mem_nhds (lt_add_one |p.1|))]
      with w hw
    exact he _ _ hw _
  · intro z t
    rw [he t t (lt_add_one _) z]
    refine (ode t z t (lt_add_one _)).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_id.abs.tendsto t).eventually (gt_mem_nhds (lt_add_one |t|))]
      with r hr
    exact he _ _ hr _

/-- Interior derivatives determine a continuous solution at both endpoints,
even when the prescribed starting time is itself an endpoint. -/
theorem closed_trajectory {G : Y → Y} {C : ℝ≥0} (hl : LipschitzWith C G)
    {φ : ℝ × Y → Y} (start : ∀ z, φ (0,z) = z)
    (ode : ∀ z t, HasDerivAt (fun r => φ (r,z)) (G (φ (t,z))) t)
    {c : ℝ → Y} (hc : Continuous c) {b : ℝ} (hb : 0 < b)
    (hd : ∀ t ∈ Ioo 0 b, HasDerivAt c (G (c t)) t)
    (t : ℝ) (ht : t ∈ Icc 0 b) (s : ℝ) (hs : s ∈ Icc (-t) (b-t)) :
    φ (s,c t) = c (s+t) := by
  let a := b/2
  have ha : a ∈ Ioo 0 b := ⟨half_pos hb,half_lt_self hb⟩
  let w := fun r => φ (r-a,c a)
  have dw (r : ℝ) : HasDerivAt w (G (w r)) r := by
    have h := (ode (c a) (r-a)).scomp r ((hasDerivAt_id' r).sub_const a)
    rw [one_smul] at h
    exact h
  have hw : EqOn w c (Icc 0 b) :=
    ODE_solution_unique_of_mem_Icc (v := fun _ => G) (s := fun _ => univ)
      (fun _ _ => hl.lipschitzOnWith) ha
      (continuous_iff_continuousAt.mpr (fun r => (dw r).continuousAt)).continuousOn
      (fun _ _ => dw _) (fun _ _ => mem_univ _) hc.continuousOn hd
      (fun _ _ => mem_univ _) (by simp [w,start])
  have h : (fun r => φ (r,c t)) = (fun r => w (r+t)) := by
    refine ODE_solution_unique_univ (v := fun _ => G) (s := fun _ => univ) (t₀ := 0)
      (fun _ => hl.lipschitzOnWith) (fun r => ⟨ode _ _,mem_univ _⟩) ?_ ?_
    · intro r
      have h := (dw (r+t)).scomp r ((hasDerivAt_id' r).add_const t)
      rw [one_smul] at h
      exact ⟨h,mem_univ _⟩
    · rw [start,zero_add,hw ht]
  exact (congrFun h s).trans (hw ⟨by linarith [hs.1],le_sub_iff_add_le.mp hs.2⟩)

end
end OnePatch.Physical.Geometry.Contour.Glancing
