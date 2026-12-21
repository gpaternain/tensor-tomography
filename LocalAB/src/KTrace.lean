import SlopeExtensionData

namespace OnePatch.Physical.Geometry.Contour
open Laurent Laurent.Circle Set Filter Topology
open scoped BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1800000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The real tail determines the entire circle. -/
theorem degree_tail_boundary (k : ℕ) {T R : ℝ} (hr : 0 < R) (ht : R < T)
    {P : FormalMultilinearSeries ℝ (ℝ × V) ℂ} {F : ℝ × V → ℂ} {H : ℂ → ℂ}
    (b : V) (hf : HasFPowerSeriesAt F P 0)
    (hb : R⁻¹ • ((1,b) : ℝ × V) ∈ EMetric.ball 0 P.radius)
    (hT : T⁻¹ • ((1,b) : ℝ × V) ∈ EMetric.ball 0 P.radius)
    (ha : ∀ z, T ≤ ‖z‖ → AnalyticAt ℂ H z)
    (he : ∀ᶠ t : ℝ in atTop, H t = Laurent.extend (k+1) F t (1,b)) (θ : ℝ) :
    boundary (hr.trans ht) (k+1) P b θ = H (point T θ) := by
  let u : ℝ × V := (1,b)
  let S (n : ℕ) (z : ℂ) := z⁻¹ ^ n * term P n u
  let A (z : ℂ) := z^k * ∑' n, S n z
  let D := {z : ℂ | R < ‖z‖}
  have hop : IsOpen D := isOpen_lt continuous_const continuous_norm
  have hd : DifferentiableOn ℂ (fun z => ∑' n, S n z) D := by
    refine Complex.differentiableOn_tsum_of_summable_norm (P.summable_norm_apply hb)
      ?_ hop ?_
    · intro n z hz
      have hn : z ≠ 0 := norm_pos_iff.mp (hr.trans hz)
      exact (((differentiableAt_id.inv hn).pow n).mul_const _).differentiableWithinAt
    intro n z hz
    change ‖z⁻¹ ^ n * term P n u‖ ≤ ‖term P n (R⁻¹ • u)‖
    rw [term_smul, norm_smul, norm_mul, norm_pow, norm_inv, norm_pow, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (inv_anti₀ hr (show R ≤ ‖z‖ from le_of_lt hz)) _) (norm_nonneg _)
  have han (z : ℂ) (hz : T ≤ ‖z‖) : AnalyticAt ℂ A z :=
    (analyticAt_id.pow k).mul (hd.analyticOnNhd hop z (lt_of_lt_of_le ht hz))
  have hl : Tendsto (fun t : ℝ => t⁻¹ • u) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul (tendsto_const_nhds (x := u))
  have htay : ∀ᶠ t : ℝ in atTop, A t = H t := by
    filter_upwards [he,hl.eventually hf.eventually_hasSum] with t h hh
    rw [h]
    have hs : HasSum (fun n => S n t) (F (t⁻¹ • u)) := by
      rw [zero_add] at hh
      apply hh.congr_fun
      intro n
      change _ = term P n (t⁻¹ • u)
      rw [term_smul]
      simp [S,Complex.real_smul]
    simp [A,hs.tsum_eq,Laurent.extend,Complex.real_smul,u]
  rw [← exterior_unique han ha htay _ (point_norm (hr.trans ht) θ).ge]
  have h₂ := (BoundedContinuousFunction.evalCLM ℂ θ).hasSum (expansion (hr.trans ht) (k+1) P b hT)
  change (BoundedContinuousFunction.evalCLM ℂ θ) (boundary (hr.trans ht) (k+1) P b) = _
  unfold A
  rw [← h₂.tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro n
  change mono (hr.trans ht) (((k+1:ℕ):ℤ)-1-n) (term P n u) θ = _
  rw [mono_apply,zpow_sub₀ (point_ne (hr.trans ht) θ) (((k+1:ℕ):ℤ)-1) n,zpow_natCast]
  norm_num [S,zpow_natCast, div_eq_mul_inv, inv_pow, mul_assoc]

end

open Laurent Laurent.Circle Frequency Metric Topology Filter Set
open scoped BoundedContinuousFunction ContDiff ComplexConjugate ENNReal ENat
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {T ρ r : ℝ} {F : Space V → ℝ × V → ℂ}
  {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
  {H : Site V → ℂ → ℂ}

variable {k : ℕ}

def degreeUncut (k : ℕ) (ht : 0 < T) (P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ)
    (x : Site V) := boundary ht (k+1) (P x.1) x.2

def degreeTail (k : ℕ) (F : Space V → ℝ × V → ℂ) (p : Site V × ℝ) :=
  Laurent.extend (k+1) (F p.1.1) p.2 (1,p.1.2)

/-- Common real Taylor radius, and the continuation on the exterior.
No contour traces or complex transport identities are part of the input. -/
structure DegreeSlopeData (k : ℕ) (T ρ r : ℝ) (F : Space V → ℝ × V → ℂ)
    (P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ)
    (H : Site V → ℂ → ℂ) : Prop where
  positive : 0 < T
  margin : (T/4)⁻¹ < ρ
  patch : 0 < r
  small : r ≤ 1
  series : ∀ x ∈ ball 0 r, HasFPowerSeriesOnBall (F x) (P x) 0 (ENNReal.ofReal ρ)
  smooth : ∀ x ∈ ball 0 r, ∀ z : ℂ, T/4 < ‖z‖ →
    ContDiffAt ℝ ∞ (Function.uncurry H) (x,z)
  holo : ∀ x ∈ ball 0 r, ∀ z : ℂ, T/4 < ‖z‖ → DifferentiableAt ℂ (H x) z
  agree : ∀ x ∈ ball 0 r, ∀ t : ℝ, T/4 < t → degreeTail k F (x,t) = H x t

theorem DegreeSlopeData.power (g : DegreeSlopeData k T ρ r F P H) {x : Site V} (hx : x ∈ ball 0 r) :
    HasFPowerSeriesAt (F x.1) (P x.1) 0 :=
  ⟨_, g.series _ (by
    simp only [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hx ⊢
    exact hx.1)⟩

theorem DegreeSlopeData.radius (g : DegreeSlopeData k T ρ r F P H) {x : Site V} (hx : x ∈ ball 0 r)
    {t : ℝ} (ht : T/4 ≤ t) :
    t⁻¹ • ((1,x.2) : ℝ × V) ∈ EMetric.ball 0 (P x.1).radius := by
  have hp := g.positive
  rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hx
  apply EMetric.ball_subset_ball (g.series x.1 (by simpa [mem_ball] using hx.1)).r_le
  rw [EMetric.mem_ball,edist_lt_ofReal,dist_zero_right,norm_smul,Prod.norm_def,norm_one,
    max_eq_left (hx.2.le.trans g.small), mul_one,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (by linarith : 0 < t))]
  exact (inv_anti₀ (by positivity) ht).trans_lt g.margin

theorem DegreeSlopeData.sum (g : DegreeSlopeData k T ρ r F P H) :
    ∀ᶠ w in 𝓝 ((0 : Space V),(0 : ℝ × V)),
      HasSum (fun n => term (P w.1) n w.2) (F w.1 w.2) := by
  have hp := g.positive
  have hρ : 0 < ρ := lt_trans (by positivity) g.margin
  filter_upwards [(continuous_fst.tendsto _).eventually (ball_mem_nhds _ g.patch),
    (continuous_snd.tendsto _).eventually (ball_mem_nhds _ hρ)] with w hw hz
  have h := (g.series w.1 hw).hasSum (y := w.2)
    (by rwa [EMetric.mem_ball,edist_lt_ofReal])
  rwa [zero_add] at h

theorem DegreeSlopeData.values (g : DegreeSlopeData k T ρ r F P H) {x : Site V} (hx : x ∈ ball 0 r)
    {t : ℝ} (ht : T/4 < t) (θ : ℝ) :
    degreeUncut k (show 0 < t by linarith [g.positive]) P x θ = H x (point t θ) := by
  have hT := g.positive
  have ha := exterior_of_joint isOpen_ball ht
    (fun x hx z hz => (g.smooth x hx z hz).of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) g.holo
  exact degree_tail_boundary k (by positivity : 0 < T/4) ht x.2 (g.power hx)
    (g.radius hx le_rfl) (g.radius hx ht.le) (fun z hz => (ha x hx z hz).1)
    ((eventually_gt_atTop _).mono fun t ht' => (g.agree x hx t ht').symm) θ

variable [FiniteDimensional ℝ V]

theorem DegreeSlopeData.localize (g : DegreeSlopeData k T ρ r F P H) {t : ℝ} (ht : T/4 < t) :
    ∃ U : Site V → ℝ →ᵇ ℂ, ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧
    EqOn U (degreeUncut k (by linarith [g.positive] : 0 < t) P) (ball 0 (r/4)) ∧
    ∀ x, x ∉ ball 0 r ∨ degreeUncut k (by linarith [g.positive] : 0 < t) P x = 0 → U x = 0 := by
  letI : ProperSpace (Site V) := FiniteDimensional.proper ℝ _
  have hr := g.patch
  have ht' : 0 < t := by linarith [g.positive]
  let b : ContDiffBump (0 : Site V) := ⟨r/4,r/2,by positivity,by linarith⟩
  let U (x : Site V) := b x • degreeUncut k ht' P x
  let G (p : Site V × ℂ) := b p.1 • H p.1 p.2
  have hz {x : Site V} (hx : x ∉ closedBall 0 (r/2)) : b x = 0 :=
    b.zero_of_le_dist (not_le.mp (mt mem_closedBall.mpr hx)).le
  have sub : closedBall (0 : Site V) (r/2) ⊆ ball 0 r := closedBall_subset_ball (half_lt_self hr)
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · apply smooth_family (isCompact_sphere (0 : ℂ) t)
      (show Continuous (point t) by unfold point; fun_prop)
      (fun θ => by simp [mem_sphere,point_norm ht']) U G
    · intro x z hz'
      by_cases hx : x ∈ closedBall 0 (r/2)
      · have e : ‖z‖ = t := by simpa [mem_sphere] using hz'
        exact (b.contDiff.comp contDiff_fst).contDiffAt.smul
          (g.smooth x (sub hx) z (ht.trans_eq e.symm))
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(continuous_fst.tendsto (x,z)).eventually
        (isClosed_closedBall.isOpen_compl.mem_nhds hx)] with y hy
      simp [G,hz hy]
    intro x θ
    by_cases hx : x ∈ closedBall 0 (r/2)
    · exact congrArg (b x • ·) (g.values (sub hx) ht θ)
    simp [U,G,hz hx]
  · apply (isCompact_closedBall (0 : Site V) (r/2)).of_isClosed_subset (isClosed_tsupport U)
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    exact Classical.byContradiction fun hn => hx (by simp [U,hz hn])
  · intro x hx
    have he : b x = 1 := (b.eventuallyEq_one_of_mem_ball hx).eq_of_nhds
    simp [U,he]
  intro x hx
  rcases hx with h|h
  · simp [U,hz (mt (@sub x) h)]
  simp [U,h]

end

open Laurent Laurent.Circle Metric Topology Filter Set
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 160000

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    {T ρ r : ℝ} {F : Space V → ℝ × V → ℂ}
    {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}

def degreeExteriorValue (k : ℕ) (L : (ℝ × V) →L[ℝ] Y) (W : Space V × Y → ℂ) (x : Site V) (z : ℂ) :=
  z^k * W (x.1,z⁻¹ • L (1,x.2))

variable {L : (ℝ × V) →L[ℝ] Y} {W : Space V × Y → ℂ}

theorem Extension.degreeExterior (k : ℕ) (g : Extension T ρ r F P L W) :
    DegreeSlopeData k T ρ r F P (degreeExteriorValue k L W) := by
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
    exact (contDiffAt_snd.pow k).mul ((g.smooth _ (hbase hx).1 _ (hi hx hz)).comp (x,z) h)
  · intro x hx z hz
    have hn : z ≠ 0 := norm_pos_iff.mp (lt_trans (by positivity) hz)
    have hd : DifferentiableAt ℂ (fun w : ℂ => w⁻¹ • L (1,x.2)) z :=
      (differentiableAt_id.inv hn).smul_const _
    have he := (g.holo _ (hbase hx).1 _ (hi hx hz)).comp z hd
    exact (differentiableAt_id.pow k).mul he
  intro x hx t h
  have hb : t⁻¹ • ((1,x.2) : ℝ × V) ∈ ball 0 ρ := by
    rw [mem_ball,dist_zero_right,norm_smul,(hbase hx).2,mul_one,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (by linarith : 0 < t))]
    exact hlt h
  have he := g.agree _ (hbase hx).1 _ hb
  rw [map_smul] at he
  have ee (v : Y) : (t : ℂ)⁻¹ • v = t⁻¹ • v := by
    rw [← Complex.ofReal_inv,show (↑(t⁻¹) : ℂ) = t⁻¹ • (1 : ℂ) by simp [Complex.real_smul],smul_assoc,one_smul]
  simp [degreeTail,degreeExteriorValue,ee,he,Laurent.extend,Complex.real_smul]

end
end OnePatch.Physical.Geometry.Contour
