import IRFlowData
namespace OnePatch.Physical.Geometry.Contour.RayBall
open Set Filter Topology Function Metric OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Projection OnePatch.Ray Glancing
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : Frame E} {φ : ℝ × (E × E) → E × E} {R : ℝ}

variable {ρ : E → ℝ} {O : Set E} {z : E × E}

/-- A compactly supported cutoff outside a fixed neighborhood of the
unit bundle gives a complete flow. The connection is skew, so the
cutoff preserves each speed sphere. -/
theorem exists_globalFlow [FiniteDimensional ℝ E]
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    (skew : ∀ x v, ⟪v,g.Γ x v v⟫ = 0) : ∃ φ, GlobalFlow g φ := by
  have hX : ContDiff ℝ ∞ (geodesicField g) :=
    ((hσ.comp contDiff_fst).clm_apply contDiff_snd).prodMk
      (((hΓ.comp contDiff_fst).clm_apply contDiff_snd).clm_apply contDiff_snd).neg
  let χ : ContDiffBump (0:E × E) := ⟨2,3,by norm_num,by norm_num⟩
  let G := fun z => χ z • geodesicField g z
  have hs : ContDiff ℝ ∞ G := χ.contDiff.smul hX
  have hk : HasCompactSupport G := χ.hasCompactSupport.smul_right
  have hd := contDiff_infty_iff_fderiv.mp hs
  obtain ⟨C,hC⟩ := hd.2.continuous.bounded_above_of_compact_support (hk.fderiv ℝ)
  have hl : LipschitzWith C.toNNReal G :=
    lipschitzWith_of_nnnorm_fderiv_le hd.1 fun p =>
      show ‖fderiv ℝ G p‖ ≤ (C.toNNReal:ℝ) from (hC p).trans (Real.le_coe_toNNReal _)
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨φ,hφ,h0,ode⟩ := autonomous G hs hk
  refine ⟨φ,hφ,h0,?_,?_,?_⟩
  · intro s z
    have hv (r : ℝ) : HasDerivAt (fun t => ‖(φ (t,z)).2‖ ^ 2) 0 r := by
      have d := ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt r (ode z r)).norm_sq
      have h : ⟪(φ (r,z)).2,(G (φ (r,z))).2⟫ = 0 := by
        simp [G,geodesicField,inner_smul_right,skew]
      change HasDerivAt (fun t => ‖(φ (t,z)).2‖ ^ 2)
        (2 * ⟪(φ (r,z)).2,(G (φ (r,z))).2⟫) r at d
      rw [h,mul_zero] at d
      exact d
    have he := is_const_of_deriv_eq_zero (fun t => (hv t).differentiableAt)
      (fun t => (hv t).deriv) s 0
    rw [h0] at he
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
  · intro t s z
    have h : (fun r => φ (r,φ (t,z))) = (fun r => φ (t+r,z)) := by
      refine ODE_solution_unique_univ (v := fun _ => G) (s := fun _ => univ) (t₀ := 0)
        (fun _ => hl.lipschitzOnWith) (fun r => ⟨ode _ _,mem_univ _⟩) ?_ ?_
      · intro r
        have h := (ode z (t+r)).scomp r ((hasDerivAt_id' r).const_add t)
        rw [one_smul] at h
        exact ⟨h,mem_univ _⟩
      · rw [h0,add_zero]
    exact congrFun h s
  · filter_upwards [gt_mem_nhds (show (1:ℝ) < 2 by norm_num)] with r hr s z hx hv
    have hχ : χ =ᶠ[𝓝 (φ (s,z))] (1 : E × E → ℝ) := by
      apply χ.eventuallyEq_one_of_mem_ball
      change φ (s,z) ∈ ball ((0:E),(0:E)) 2
      rw [← ball_prod_same]
      exact ⟨closedBall_subset_ball hr hx,by rw [mem_ball,dist_zero_right,hv]; norm_num⟩
    filter_upwards [(ode z s).continuousAt.tendsto.eventually hχ] with u hu
    change χ (φ (u,z)) = 1 at hu
    simpa only [G,hu,one_smul] using ode z u

theorem flow_spec [FiniteDimensional ℝ E]
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    (skew : ∀ x v, ⟪v,g.Γ x v v⟫ = 0) : GlobalFlow g (flow g) :=
  Classical.epsilon_spec (exists_globalFlow hσ hΓ skew)


end
end OnePatch.Physical.Geometry.Contour.RayBall
