import SlopeExtensionData
import UniformCircle

namespace OnePatch.Physical.Geometry.Contour
open Laurent Laurent.Circle Metric Topology Filter Set
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 170000

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    {T ρ r : ℝ} {F : Space V → ℝ × V → ℂ}
    {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {L : (ℝ × V) →L[ℝ] Y} {W : Space V × Y → ℂ}

abbrev CSite (V : Type*) := Space V × V × V

def liftedSlope (L : (ℝ × V) →L[ℝ] Y) (x : CSite V) :=
  L (1,x.2.1) + Complex.I • L (0,x.2.2)

def continued (L : (ℝ × V) →L[ℝ] Y) (W : Space V × Y → ℂ) (p : CSite V × ℂ) :=
  p.2 * W (p.1.1,p.2⁻¹ • liftedSlope L p.1)

omit [IsScalarTower ℝ ℂ Y] in
theorem Extension.valid (g : Extension T ρ r F P L W) {x : CSite V} {z : ℂ}
    (hx : x ∈ ball 0 r) (hz : ‖z‖ = T/2) :
    x.1 ∈ ball 0 r ∧ z⁻¹ • liftedSlope L x ∈ ball 0 ρ := by
  have ht := g.positive
  rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hx
  have hb := hx.2.trans_le g.small
  rw [Prod.norm_def,max_lt_iff] at hb
  refine ⟨by simpa [mem_ball] using hx.1,?_⟩
  have hi : ‖liftedSlope L x‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Complex.norm_I,one_mul]
    apply (add_le_add (L.le_opNorm _) (L.le_opNorm _)).trans
    simp only [Prod.norm_def,norm_zero,norm_one,max_eq_left hb.1.le,
      max_eq_right (norm_nonneg _),mul_one]
    linarith only [g.norm,mul_le_of_le_one_right (norm_nonneg L) hb.2.le]
  rw [mem_ball,dist_zero_right,norm_smul,norm_inv,hz]
  apply (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (T/2)⁻¹)).trans_lt
  rw [show (T/2)⁻¹ * 2 = (T/4)⁻¹ by field_simp; ring]
  exact g.margin

theorem Extension.joint (g : Extension T ρ r F P L W) {x : CSite V} {z : ℂ}
    (hx : x ∈ ball 0 r) (hz : ‖z‖ = T/2) :
    ContDiffAt ℝ ∞ (continued L W) (x,z) := by
  have sm : ContDiff ℝ ∞ (fun p : ℂ × Y => p.1 • p.2) :=
    (((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] Y →L[ℂ] Y).contDiff.comp
      contDiff_fst).clm_apply contDiff_snd).restrict_scalars ℝ
  have sl : ContDiff ℝ ∞ (liftedSlope L) :=
    (L.contDiff.comp (contDiff_const.prodMk contDiff_snd.fst)).add
      (sm.comp (contDiff_const.prodMk
        (L.contDiff.comp (contDiff_const.prodMk contDiff_snd.snd))))
  have hn : z ≠ 0 := norm_pos_iff.mp ((half_pos g.positive).trans_eq hz.symm)
  have hd : ContDiffAt ℝ ∞ (fun p : CSite V × ℂ => p.2⁻¹ • liftedSlope L p.1) (x,z) :=
    sm.contDiffAt.comp (x,z) (((show ContDiffAt ℝ ∞ Prod.snd (x,z)
      from contDiffAt_snd).inv hn).prodMk (sl.comp contDiff_fst).contDiffAt)
  obtain ⟨h₁,h₂⟩ := g.valid hx hz
  exact contDiffAt_snd.mul ((g.smooth _ h₁ _ h₂).comp (x,z) (contDiffAt_fst.fst.prodMk hd))

variable [FiniteDimensional ℝ V]

theorem Extension.inner (g : Extension T ρ r F P L W) :
    ∃ U : CSite V → ℝ →ᵇ ℂ, ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧
      ∀ x ∈ ball 0 (r/2), ∀ θ, U x θ = continued L W (x,point (T/2) θ) := by
  haveI : ProperSpace (CSite V) := FiniteDimensional.proper ℝ _
  have hr := g.patch
  have ht := half_pos g.positive
  let b : ContDiffBump (0 : CSite V) := ⟨r/2,3*r/4,by positivity,by linarith⟩
  let G (p : CSite V × ℂ) := b p.1 • continued L W p
  have hz {x : CSite V} (hx : x ∉ closedBall 0 (3*r/4)) : b x = 0 :=
    b.zero_of_le_dist (not_le.mp (mt mem_closedBall.mpr hx)).le
  have sub : closedBall (0 : CSite V) (3*r/4) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
  have sm (x : CSite V) (z : ℂ) (hz' : z ∈ sphere 0 (T/2)) : ContDiffAt ℝ ∞ G (x,z) := by
    by_cases hx : x ∈ closedBall 0 (3*r/4)
    · exact (b.contDiff.comp contDiff_fst).contDiffAt.smul
        (g.joint (sub hx) (mem_sphere_zero_iff_norm.mp hz'))
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto (x,z)).eventually
      (isClosed_closedBall.isOpen_compl.mem_nhds hx)] with y hy
    simp [G,hz hy]
  have hp (θ : ℝ) : point (T/2) θ ∈ sphere (0:ℂ) (T/2) :=
    mem_sphere_zero_iff_norm.mpr (point_norm ht θ)
  have hc : Continuous (point (T/2)) := by unfold point; fun_prop
  have hU (x : CSite V) : ∃ U : ℝ →ᵇ ℂ, ∀ θ, U θ = G (x,point (T/2) θ) := by
    have h : ContinuousOn (fun z => G (x,z)) (sphere 0 (T/2)) := by
      intro z h
      exact ((sm x z h).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    obtain ⟨M,hM⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn h
    exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _
      (h.comp_continuous hc hp) M (fun θ => hM _ (hp θ)),fun _ => rfl⟩
  choose U h using hU
  refine ⟨U,smooth_family (isCompact_sphere _ _) hc hp U G sm h,?_,?_⟩
  · apply (isCompact_closedBall (0 : CSite V) (3*r/4)).of_isClosed_subset (isClosed_tsupport U)
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    apply Classical.byContradiction
    intro hn
    apply hx
    ext θ
    simp [h,G,hz hn]
  intro x hx θ
  have he : b x = 1 := (b.eventuallyEq_one_of_mem_ball hx).eq_of_nhds
  simp [h,G,he]

end
end OnePatch.Physical.Geometry.Contour
