import LocalTrace

namespace OnePatch.Physical.Geometry.Contour
open Laurent Laurent.Circle Metric Topology Filter Set
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 160000

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    {T ρ r : ℝ} {F : Space V → ℝ × V → ℂ}
    {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}

def exteriorValue (L : (ℝ × V) →L[ℝ] Y) (W : Space V × Y → ℂ) (x : Site V) (z : ℂ) :=
  z * W (x.1,z⁻¹ • L (1,x.2))

/-- A complex extension of the original slopes. The same radius works
at all real base points, for all orders of differentiation. -/
structure Extension (T ρ r : ℝ) (F : Space V → ℝ × V → ℂ)
    (P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ)
    (L : (ℝ × V) →L[ℝ] Y) (W : Space V × Y → ℂ) : Prop where
  positive : 0 < T
  margin : (T/4)⁻¹ < ρ
  patch : 0 < r
  small : r ≤ 1
  norm : ‖L‖ ≤ 1
  series : ∀ x ∈ ball 0 r, HasFPowerSeriesOnBall (F x) (P x) 0 (ENNReal.ofReal ρ)
  smooth : ∀ x ∈ ball 0 r, ∀ z ∈ ball 0 ρ, ContDiffAt ℝ ∞ W (x,z)
  holo : ∀ x ∈ ball 0 r, ∀ z ∈ ball 0 ρ, DifferentiableAt ℂ (fun y => W (x,y)) z
  agree : ∀ x ∈ ball 0 r, ∀ u ∈ ball 0 ρ, W (x,L u) = F x u

variable {L : (ℝ × V) →L[ℝ] Y} {W : Space V × Y → ℂ}

omit [IsScalarTower ℝ ℂ Y] in
theorem Extension.samples (g : Extension T ρ r F P L W) :
    ∀ᶠ z in 𝓝 (0 : ℝ × V), ∀ᶠ x in 𝓝 (0 : Space V),
      ContDiffAt ℝ ∞ (fun y => (F y z).re) x := by
  have ht := g.positive
  have hp : 0 < ρ := lt_trans (by positivity) g.margin
  filter_upwards [ball_mem_nhds _ hp] with z hz
  have hL : L z ∈ ball 0 ρ := by
    rw [mem_ball,dist_zero_right] at hz ⊢
    exact (L.le_opNorm z).trans_lt
      ((mul_le_of_le_one_left (norm_nonneg _) g.norm).trans_lt hz)
  filter_upwards [ball_mem_nhds _ g.patch] with x hx
  have e : (fun y => F y z) =ᶠ[𝓝 x] fun y => W (y,L z) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact (g.agree y hy z hz).symm
  have h : ContDiffAt ℝ ∞ (fun y => F y z) x :=
    ((g.smooth x hx _ hL).comp x (contDiffAt_id.prodMk contDiffAt_const)).congr_of_eventuallyEq e
  exact Complex.reCLM.contDiff.contDiffAt.comp x h

theorem Extension.exterior (g : Extension T ρ r F P L W) :
    SlopeData T ρ r F P (exteriorValue L W) := by
  have ht := g.positive
  have hlt {t : ℝ} (h : T/4 < t) : t⁻¹ < ρ :=
    (inv_anti₀ (by positivity) h.le).trans_lt g.margin
  have hbase {x : Site V} (h : x ∈ ball 0 r) : x.1 ∈ ball 0 r ∧
      ‖((1,x.2) : ℝ × V)‖ = 1 := by
    rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at h
    exact ⟨by simpa [mem_ball] using h.1,by rw [Prod.norm_def,norm_one,max_eq_left (h.2.le.trans g.small)]⟩
  have hi {x : Site V} {z : ℂ} (h : x ∈ ball 0 r) (hz : T/4 < ‖z‖) :
      z⁻¹ • L (1,x.2) ∈ ball 0 ρ := by
    rw [mem_ball,dist_zero_right,norm_smul,norm_inv]
    have h₀ := L.le_opNorm (1,x.2)
    rw [(hbase h).2,mul_one] at h₀
    exact (mul_le_of_le_one_right (by positivity) (h₀.trans g.norm)).trans_lt (hlt hz)
  refine ⟨ht,g.margin,g.patch,g.small,g.series,?_,?_,?_⟩
  · intro x hx z hz
    have hn : z ≠ 0 := norm_pos_iff.mp (lt_trans (by positivity) hz)
    have sm : ContDiff ℝ ∞ (fun p : ℂ × Y => p.1 • p.2) :=
      (((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] Y →L[ℂ] Y).contDiff.comp
        contDiff_fst).clm_apply contDiff_snd).restrict_scalars ℝ
    have h : ContDiffAt ℝ ∞ (fun p : Site V × ℂ => (p.1.1,p.2⁻¹ • L (1,p.1.2))) (x,z) :=
      contDiffAt_fst.fst.prodMk (sm.contDiffAt.comp (x,z) (((show ContDiffAt ℝ ∞ Prod.snd (x,z) from contDiffAt_snd).inv hn).prodMk
        (L.contDiff.contDiffAt.comp (x,z) ((contDiffAt_const (c := (1 : ℝ))).prodMk contDiffAt_fst.snd))))
    exact contDiffAt_snd.mul ((g.smooth _ (hbase hx).1 _ (hi hx hz)).comp (x,z) h)
  · intro x hx z hz
    have hn : z ≠ 0 := norm_pos_iff.mp (lt_trans (by positivity) hz)
    have hd : DifferentiableAt ℂ (fun w : ℂ => w⁻¹ • L (1,x.2)) z :=
      (differentiableAt_id.inv hn).smul_const _
    have he := (g.holo _ (hbase hx).1 _ (hi hx hz)).comp z hd
    exact differentiableAt_id.mul he
  intro x hx t h
  have hb : t⁻¹ • ((1,x.2) : ℝ × V) ∈ ball 0 ρ := by
    rw [mem_ball,dist_zero_right,norm_smul,(hbase hx).2,mul_one,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (by linarith : 0 < t))]
    exact hlt h
  have he := g.agree _ (hbase hx).1 _ hb
  rw [map_smul] at he
  have ee (v : Y) : (t : ℂ)⁻¹ • v = t⁻¹ • v := by
    rw [← Complex.ofReal_inv,show (↑(t⁻¹) : ℂ) = t⁻¹ • (1 : ℂ) by simp [Complex.real_smul],smul_assoc,one_smul]
  simp [tail,exteriorValue,ee,he,Laurent.extend,Complex.real_smul]

end
end OnePatch.Physical.Geometry.Contour
