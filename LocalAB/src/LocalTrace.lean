import ExteriorSeries
import CircleFamily
import MixedExterior
import RealTransport
import CirclePatch
import CentreMass
import BaseScale
import ComplexRadius
import SmoothGerm

namespace OnePatch.Physical.Geometry.Contour
open Laurent Laurent.Circle Frequency Metric Topology Filter Set
open scoped BoundedContinuousFunction ContDiff ComplexConjugate ENNReal ENat
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {T ρ r : ℝ} {F : Space V → ℝ × V → ℂ}
  {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
  {H : Site V → ℂ → ℂ}

def uncut (ht : 0 < T) (P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ)
    (x : Site V) := boundary ht 2 (P x.1) x.2

def tail (F : Space V → ℝ × V → ℂ) (p : Site V × ℝ) :=
  Laurent.extend 2 (F p.1.1) p.2 (1,p.1.2)

/-- Common real Taylor radius, and the continuation on the exterior.
No contour traces or complex transport identities are part of the input. -/
structure SlopeData (T ρ r : ℝ) (F : Space V → ℝ × V → ℂ)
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
  agree : ∀ x ∈ ball 0 r, ∀ t : ℝ, T/4 < t → tail F (x,t) = H x t

theorem SlopeData.power (g : SlopeData T ρ r F P H) {x : Site V} (hx : x ∈ ball 0 r) :
    HasFPowerSeriesAt (F x.1) (P x.1) 0 :=
  ⟨_, g.series _ (by
    simp only [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hx ⊢
    exact hx.1)⟩

theorem SlopeData.radius (g : SlopeData T ρ r F P H) {x : Site V} (hx : x ∈ ball 0 r)
    {t : ℝ} (ht : T/4 ≤ t) :
    t⁻¹ • ((1,x.2) : ℝ × V) ∈ EMetric.ball 0 (P x.1).radius := by
  have hp := g.positive
  rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hx
  apply EMetric.ball_subset_ball (g.series x.1 (by simpa [mem_ball] using hx.1)).r_le
  rw [EMetric.mem_ball,edist_lt_ofReal,dist_zero_right,norm_smul,Prod.norm_def,norm_one,
    max_eq_left (hx.2.le.trans g.small), mul_one,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (by linarith : 0 < t))]
  exact (inv_anti₀ (by positivity) ht).trans_lt g.margin

theorem SlopeData.sum (g : SlopeData T ρ r F P H) :
    ∀ᶠ w in 𝓝 ((0 : Space V),(0 : ℝ × V)),
      HasSum (fun n => term (P w.1) n w.2) (F w.1 w.2) := by
  have hp := g.positive
  have hρ : 0 < ρ := lt_trans (by positivity) g.margin
  filter_upwards [(continuous_fst.tendsto _).eventually (ball_mem_nhds _ g.patch),
    (continuous_snd.tendsto _).eventually (ball_mem_nhds _ hρ)] with w hw hz
  have h := (g.series w.1 hw).hasSum (y := w.2)
    (by rwa [EMetric.mem_ball,edist_lt_ofReal])
  rwa [zero_add] at h

theorem SlopeData.values (g : SlopeData T ρ r F P H) {x : Site V} (hx : x ∈ ball 0 r)
    {t : ℝ} (ht : T/4 < t) (θ : ℝ) :
    uncut (show 0 < t by linarith [g.positive]) P x θ = H x (point t θ) := by
  have hT := g.positive
  have ha := exterior_of_joint isOpen_ball ht
    (fun x hx z hz => (g.smooth x hx z hz).of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) g.holo
  exact tail_boundary (by positivity : 0 < T/4) ht x.2 (g.power hx)
    (g.radius hx le_rfl) (g.radius hx ht.le) (fun z hz => (ha x hx z hz).1)
    ((eventually_gt_atTop _).mono fun t ht' => (g.agree x hx t ht').symm) θ

variable [FiniteDimensional ℝ V]

theorem SlopeData.localize (g : SlopeData T ρ r F P H) {t : ℝ} (ht : T/4 < t) :
    ∃ U : Site V → ℝ →ᵇ ℂ, ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧
    EqOn U (uncut (by linarith [g.positive] : 0 < t) P) (ball 0 (r/4)) ∧
    ∀ x, x ∉ ball 0 r ∨ uncut (by linarith [g.positive] : 0 < t) P x = 0 → U x = 0 := by
  letI : ProperSpace (Site V) := FiniteDimensional.proper ℝ _
  have hr := g.patch
  have ht' : 0 < t := by linarith [g.positive]
  let b : ContDiffBump (0 : Site V) := ⟨r/4,r/2,by positivity,by linarith⟩
  let U (x : Site V) := b x • uncut ht' P x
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
end OnePatch.Physical.Geometry.Contour
