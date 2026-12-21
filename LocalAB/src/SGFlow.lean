import SGFlowBase
import SCGlobal

namespace OnePatch.Physical.Geometry.Contour.Glancing
open Set Filter Topology Function Metric OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Projection OnePatch.Ray
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {E Q : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : Ray.Family E Q} {g : RankTwo.Frame E} {K : Set E}

/-- A complete smooth extension of geodesic transport preserves speed at
every time and recovers the entire closed chord from any marked point. -/
theorem ambient_flow [FiniteDimensional ℝ E]
    (hg : Geodesic γ g) (paths : ∀ q, Continuous (rayPoint γ q))
    (hK : IsCompact K) (hpaths : ∀ q, ∀ t ∈ Icc 0 (γ.len q), (γ.path q t).1 ∈ K)
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ) (skew : ∀ x v, ⟪v,g.Γ x v v⟫ = 0) :
    ∃ φ : ℝ × (E × E) → E × E, ContDiff ℝ ∞ φ ∧ (∀ z, φ (0,z) = z) ∧
      (∀ q, ∀ t ∈ Icc 0 (γ.len q), ∀ s ∈ Icc (-t) (γ.len q - t),
        φ (s,rayPoint γ q t) = rayPoint γ q (s+t)) ∧
      (∀ s z, ‖(φ (s,z)).2‖ = ‖z.2‖) ∧
      ∀ (s : ℝ) (z : E × E), (φ (s,z)).1 ∈ K → ‖(φ (s,z)).2‖ = 1 →
        ∀ᶠ r in 𝓝 s, HasDerivAt (fun t => φ (t,z))
          (g.σ (φ (r,z)).1 (φ (r,z)).2,-g.Γ (φ (r,z)).1 (φ (r,z)).2 (φ (r,z)).2) r := by
  let X := fun z : E × E => (g.σ z.1 z.2,-g.Γ z.1 z.2 z.2)
  have hX : ContDiff ℝ ∞ X :=
    ((hσ.comp contDiff_fst).clm_apply contDiff_snd).prodMk
      ((((hΓ.comp contDiff_fst).clm_apply contDiff_snd).clm_apply contDiff_snd).neg)
  obtain ⟨R,hR,hsub⟩ := hK.isBounded.subset_ball_lt 1 0
  let χ : ContDiffBump (0:E × E) := ⟨R,R+1,by linarith,lt_add_one _⟩
  have hχ (z : E × E) (hx : z.1 ∈ K) (hv : ‖z.2‖ = 1) : χ =ᶠ[𝓝 z] (1 : E × E → ℝ) := by
    apply χ.eventuallyEq_one_of_mem_ball
    change z ∈ ball ((0:E),(0:E)) R
    rw [← ball_prod_same]
    exact ⟨hsub hx,by rw [mem_ball,dist_zero_right,hv]; exact hR⟩
  let G := fun z => χ z • X z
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
  · intro q
    refine closed_trajectory hl h0 ode (paths q) (γ.pos q) ?_
    intro t ht
    obtain ⟨h₁,h₂⟩ := hg q t ht
    have hc : χ (rayPoint γ q t) = 1 :=
      (hχ _ (hpaths q t (Ioo_subset_Icc_self ht)) (γ.path q t).2.property).self_of_nhds
    rw [show G (rayPoint γ q t) = X (rayPoint γ q t) by simp only [G,hc,one_smul]]
    exact h₁.prodMk h₂
  · intro s z
    have hv (r : ℝ) : HasDerivAt (fun t => ‖(φ (t,z)).2‖ ^ 2) 0 r := by
      have d := ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt r (ode z r)).norm_sq
      have h : ⟪(φ (r,z)).2,(G (φ (r,z))).2⟫ = 0 := by
        simp [G,X,inner_smul_right,skew]
      change HasDerivAt (fun t => ‖(φ (t,z)).2‖ ^ 2)
        (2 * ⟪(φ (r,z)).2,(G (φ (r,z))).2⟫) r at d
      rw [h,mul_zero] at d
      exact d
    have he := is_const_of_deriv_eq_zero (fun t => (hv t).differentiableAt)
      (fun t => (hv t).deriv) s 0
    rw [h0] at he
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
  · intro s z hx hv
    filter_upwards [(ode z s).continuousAt.tendsto.eventually (hχ _ hx hv)] with r hr
    change χ (φ (r,z)) = 1 at hr
    simpa only [G,hr,one_smul,X] using ode z r

end
end OnePatch.Physical.Geometry.Contour.Glancing
