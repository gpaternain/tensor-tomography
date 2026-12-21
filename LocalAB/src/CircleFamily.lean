import CircleLinear
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue

/-! Smoothness in the uniform norm from joint smoothness at the compact set
of trace points. No differentiability of the parametrization is needed. -/
namespace OnePatch.Physical.Geometry.Contour
open Filter Metric
open scoped BoundedContinuousFunction ContDiff Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set ℂ} {φ : ℝ → ℂ}

private theorem lift_family (hk : IsCompact K) (hc : Continuous φ)
    (hp : ∀ θ, φ θ ∈ K) {D : ℂ → E →L[ℝ] ℂ} (hd : ContinuousOn D K) :
    ∃ L : E →L[ℝ] (ℝ →ᵇ ℂ), ∀ v θ, L v θ = D (φ θ) v := by
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn hd
  let g : ℝ →ᵇ E →L[ℝ] ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun θ => D (φ θ)) (hd.comp_continuous hc hp) M (fun θ => hM _ (hp θ))
  let A : E →ₗ[ℝ] (ℝ →ᵇ ℂ) :=
    { toFun := fun v => (ContinuousLinearMap.apply ℝ ℂ v).compLeftContinuousBounded ℝ g
      map_add' := by
        intro a b
        ext θ
        exact map_add (D (φ θ)) a b
      map_smul' := by
        intro c a
        ext θ
        exact map_smul (D (φ θ)) c a }
  have hb (v : E) : ‖A v‖ ≤ M * ‖v‖ := by
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro θ
    exact ((D (φ θ)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hM _ (hp θ)) (norm_nonneg _))
  exact ⟨A.mkContinuous M hb, fun _ _ => rfl⟩

private theorem family_diff (hk : IsCompact K) (hc : Continuous φ)
    (hp : ∀ θ, φ θ ∈ K) (U : E → ℝ →ᵇ ℂ) (F : E × ℂ → ℂ)
    (hf : ∀ x z, z ∈ K → ContDiffAt ℝ ∞ F (x,z))
    (he : ∀ x θ, U x θ = F (x,φ θ)) :
    Differentiable ℝ U ∧ ∀ v, ∃ G : E × ℂ → ℂ,
      (∀ x z, z ∈ K → ContDiffAt ℝ ∞ G (x,z)) ∧
      ∀ x θ, fderiv ℝ U x v θ = G (x,φ θ) := by
  let D (x : E) (z : ℂ) := (fderiv ℝ F (x,z)).comp (ContinuousLinearMap.inl ℝ E ℂ)
  have hD (x : E) (z : ℂ) (hz : z ∈ K) :
      ContDiffAt ℝ ∞ (fun p : E × ℂ => D p.1 p.2) (x,z) :=
    ((hf x z hz).fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const
  have hd (x : E) (z : ℂ) (hz : z ∈ K) :
      HasFDerivAt (fun y => F (y,z)) (D x z) x :=
    ((hf x z hz).differentiableAt (by simp)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const z x))
  have hU (x : E) : ∃ L : E →L[ℝ] (ℝ →ᵇ ℂ), HasFDerivAt U L x ∧
      ∀ v θ, L v θ = D x (φ θ) v := by
    have hcont : ContinuousOn (D x) K := by
      intro z hz
      exact ((hD x z hz).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    obtain ⟨L,hL⟩ := lift_family hk hc hp hcont
    refine ⟨L, ?_, hL⟩
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    have hev : ∀ᶠ y in 𝓝 x, ∀ z ∈ K, ‖D y z - D x z‖ < ε := by
      apply hk.eventually_forall_of_forall_eventually
      intro z hz
      have hh : ContinuousAt (fun p : E × ℂ => D x p.2) (x,z) :=
        ContinuousAt.comp (f := fun p : E × ℂ => (x,p.2)) (x := (x,z))
          (hD x z hz).continuousAt (continuousAt_const.prodMk continuousAt_snd)
      exact ((hD x z hz).continuousAt.sub hh).norm.eventually
        (gt_mem_nhds (by simpa using hε))
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp hev
    filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with h hh
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro θ
    change ‖U (x+h) θ - U x θ - L h θ‖ ≤ ε * ‖h‖
    rw [he, he, hL]
    have hi : x + h ∈ ball x r := by simpa [mem_ball] using hh
    have hv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (φ := D x (φ θ)) (fun y _ => (hd y (φ θ) (hp θ)).hasFDerivWithinAt)
      (fun y hy => (hb hy _ (hp θ)).le) (convex_ball x r) (mem_ball_self hr) hi
    simpa using hv
  refine ⟨fun x => (hU x).choose_spec.1.differentiableAt, fun v =>
    ⟨fun p => D p.1 p.2 v, fun x z hz => (hD x z hz).clm_apply contDiffAt_const, ?_⟩⟩
  intro x θ
  obtain ⟨L,hL,e⟩ := hU x
  rw [hL.fderiv, e]

theorem smooth_family [FiniteDimensional ℝ E] (hk : IsCompact K) (hc : Continuous φ)
    (hp : ∀ θ, φ θ ∈ K) (U : E → ℝ →ᵇ ℂ) (F : E × ℂ → ℂ)
    (hf : ∀ x z, z ∈ K → ContDiffAt ℝ ∞ F (x,z))
    (he : ∀ x θ, U x θ = F (x,φ θ)) :
    ContDiff ℝ ∞ U := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing U F with
  | zero => simpa using (family_diff hk hc hp U F hf he).1.continuous
  | succ n ih =>
    obtain ⟨hd, h⟩ := family_diff hk hc hp U F hf he
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨hd, by simp, contDiff_clm_apply_iff.mpr ?_⟩
    intro v
    obtain ⟨G,hg,e⟩ := h v
    exact ih _ G hg e

end
end OnePatch.Physical.Geometry.Contour
