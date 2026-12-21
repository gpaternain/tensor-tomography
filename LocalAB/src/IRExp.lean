import IRAgree
import ICClosed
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

variable {ψ : ℝ × (E × E) → E × E} {t : ℝ}

/-- The whole exponential germ is independent of the extension, even
when one or both ends of the segment belong to the sphere. -/
theorem GlobalFlow.exp_eq (H : GlobalFlow g φ) (J : GlobalFlow g ψ)
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    (hu : ‖z.2‖ = 1) (ht : 0 < t)
    (hp : ∀ s ∈ Icc 0 t, (φ (s,z)).1 ∈ closedBall (0:E) 1) :
    expFlow φ z.1 =ᶠ[𝓝 (t • z.2)] expFlow ψ z.1 := by
  obtain ⟨R,hR,hφ,hψ⟩ := (H.ode.and J.ode).exists_gt
  let y := t • z.2
  let v := fun w : E => ‖w‖⁻¹ • w
  have hn : ‖y‖ = t := by unfold y; rw [norm_smul,Real.norm_of_nonneg ht.le,hu,mul_one]
  have hne : ‖y‖ ≠ 0 := by rw [hn]; exact ht.ne'
  have hv : v y = z.2 := by
    unfold v
    rw [hn]
    exact inv_smul_smul₀ ht.ne' _
  have hcont : ContinuousAt v y :=
    (continuousAt_id.norm.inv₀ hne).smul continuousAt_id
  let P := fun (w : E) (u : ℝ) => ‖(φ (‖w‖ * u,z.1,v w)).1‖ < R
  have hP : ∀ u ∈ Icc (0:ℝ) 1, ∀ᶠ p : E × ℝ in 𝓝 (y,u), P p.1 p.2 := by
    intro u hu'
    have hc₁ : ContinuousAt (fun p : E × ℝ => v p.1) (y,u) :=
      ContinuousAt.comp (g := v) (f := Prod.fst) (x := (y,u)) hcont continuousAt_fst
    have hc₂ : ContinuousAt (fun p : E × ℝ => (‖p.1‖ * p.2,z.1,v p.1)) (y,u) :=
      (continuousAt_fst.norm.mul continuousAt_snd).prodMk (continuousAt_const.prodMk hc₁)
    have hc : ContinuousAt (fun p : E × ℝ => ‖(φ (‖p.1‖ * p.2,z.1,v p.1)).1‖) (y,u) :=
      (H.smooth.continuous.continuousAt.comp hc₂).fst.norm
    have h := hp (t*u) ⟨mul_nonneg ht.le hu'.1,mul_le_of_le_one_right ht.le hu'.2⟩
    rw [mem_closedBall,dist_zero_right] at h
    have h0 : ‖(φ (‖y‖ * u,z.1,v y)).1‖ < R := by
      rw [hn,hv]
      exact h.trans_lt hR
    exact hc.eventually (gt_mem_nhds h0)
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually (P := P) hP,
    continuous_norm.continuousAt.eventually_ne hne] with w hw hw'
  have hu' : ‖(z.1,v w).2‖ = 1 := by
    change ‖‖w‖⁻¹ • w‖ = 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),inv_mul_cancel₀ hw']
  have hp' : ∀ s ∈ Icc 0 ‖w‖, (φ (s,(z.1,v w))).1 ∈ closedBall (0:E) R := by
    intro s hs
    have hpos := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw')
    have he : ‖(φ (‖w‖*(s / ‖w‖),z.1,v w)).1‖ < R :=
      hw (s / ‖w‖) ⟨div_nonneg hs.1 hpos.le,(div_le_one hpos).mpr hs.2⟩
    rw [mul_div_cancel₀ _ hw'] at he
    rw [mem_closedBall,dist_zero_right]
    exact he.le
  exact congrArg Prod.fst (H.agree_on J hσ hΓ hφ hψ isPreconnected_Icc
    ⟨le_rfl,norm_nonneg w⟩ hu' hp' ‖w‖ ⟨norm_nonneg w,le_rfl⟩)

theorem GlobalFlow.noConjugate (H : GlobalFlow g φ) (J : GlobalFlow g ψ)
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    (hn : ClosedNoConjugate φ) : ClosedNoConjugate ψ := by
  intro z hz hu t ht hp
  have he := J.exp_eq H hσ hΓ hu ht hp
  rw [he.fderiv_eq]
  refine hn z hz hu t ht ?_
  intro s hs
  rw [← J.agree H hσ hΓ isPreconnected_Icc ⟨le_rfl,ht.le⟩ hu hp s hs]
  exact hp s hs


end
end OnePatch.Physical.Geometry.Contour.RayBall
