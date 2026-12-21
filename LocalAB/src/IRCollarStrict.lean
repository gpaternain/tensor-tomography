import IRCollarBound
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

theorem radial_along (g : Frame E) (r : ℝ) :
    along g (radial r) = along g ballFunction := by
  funext z
  have h := (hasStrictFDerivAt_norm_sq z.1).hasFDerivAt
  unfold along
  rw [show fderiv ℝ (radial r) z.1 = _ from (h.sub_const (r^2)).fderiv,
    show fderiv ℝ ballFunction z.1 = _ from (h.sub_const (1:ℝ)).fderiv]

omit [InnerProductSpace ℝ E] in
theorem radial_zero {r : ℝ} (hr : 0 < r) (x : E) : radial r x = 0 ↔ ‖x‖ = r := by
  unfold radial
  constructor
  · intro h
    nlinarith [norm_nonneg x]
  · intro h
    rw [h,sub_self]

theorem radial_strict {r : ℝ} (hr : 0 < r)
    (h : ∀ z : E × E, ‖z.1‖ = r → ‖z.2‖ = 1 → along g ballFunction z = 0 →
       0 < fderiv ℝ (along g ballFunction) z (geodesicField g z)) :
    StrictBoundary g (radial r) (ball (0:E) r) := by
  refine ⟨(contDiff_norm_sq ℝ).sub contDiff_const,
    fun x => (radial_neg hr x).symm,?_,?_,?_⟩
  · intro x
    rw [closure_ball _ hr.ne']
    exact (radial_le hr x).symm
  · intro x hx he
    have hn := (radial_zero hr x).mp hx
    have he' := DFunLike.congr_fun he x
    have hd := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (r^2)
    rw [show fderiv ℝ (radial r) x = _ from hd.fderiv] at he'
    simp [real_inner_self_eq_norm_sq,hn,hr.ne'] at he'
  · rw [radial_along]
    exact fun z hz => h z ((radial_zero hr _).mp hz)

/-- Tangencies with nonpositive second derivative on a compact shell form
a compact set. Its set of radii misses a neighborhood of the unit radius. -/
theorem collar_strict [FiniteDimensional ℝ E]
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    (bd : StrictBoundary g ballFunction (ball (0:E) 1)) :
    ∀ᶠ r in 𝓝 (1:ℝ), StrictBoundary g (radial r) (ball (0:E) r) := by
  have hL : ContDiff ℝ ∞ (along g ballFunction) :=
    ((bd.1.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply
      ((hσ.comp contDiff_fst).clm_apply contDiff_snd)
  have hG : ContDiff ℝ ∞ (geodesicField g) :=
    ((hσ.comp contDiff_fst).clm_apply contDiff_snd).prodMk
      (((hΓ.comp contDiff_fst).clm_apply contDiff_snd).clm_apply contDiff_snd).neg
  let A := fun z => fderiv ℝ (along g ballFunction) z (geodesicField g z)
  have hA : Continuous A := ((hL.fderiv_right (m := ∞) (by simp)).clm_apply hG).continuous
  let K := closedBall (0:E) 2 ×ˢ sphere (0:E) 1
  have hk : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  let S := K ∩ ({z | along g ballFunction z = 0} ∩ {z | A z ≤ 0})
  have hs : IsCompact S := hk.inter_right
    ((isClosed_eq hL.continuous continuous_const).inter (isClosed_le hA continuous_const))
  have hc := (hs.image continuous_fst.norm).isClosed
  have hn : (1:ℝ) ∉ (fun z : E × E => ‖z.1‖) '' S := by
    rintro ⟨z,⟨hz,hz₁,hz₂⟩,hr⟩
    have hu := hz.2
    rw [mem_sphere,dist_zero_right] at hu
    have h0 := (ball_zero z.1).mp (by rw [mem_sphere,dist_zero_right]; exact hr)
    exact (not_le_of_gt (bd.2.2.2.2 z h0 hu hz₁)) hz₂
  filter_upwards [hc.isOpen_compl.mem_nhds hn,lt_mem_nhds (zero_lt_one : (0:ℝ) < 1),
    gt_mem_nhds (show (1:ℝ) < 2 by norm_num)] with r h hr hr'
  apply radial_strict hr
  intro z hz hu ht
  by_contra! ha
  refine h ⟨z,⟨⟨?_,?_⟩,ht,ha⟩,hz⟩
  · rw [mem_closedBall,dist_zero_right,hz]
    exact le_of_lt hr'
  · rw [mem_sphere,dist_zero_right,hu]


end
end OnePatch.Physical.Geometry.Contour.RayBall
