import Strip
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
open MeasureTheory Filter Set Topology
open scoped InnerProductSpace

/-!
Holomorphic translation families on a fixed compact coordinate set.
The parameter may translate one radial or slope coordinate. All
integration coordinates, including the real part of that coordinate,
belong to X. The derivative is obtained in the sup norm first and
passed to L² by a continuous linear map. No interchange of pointwise
limits with L² norms is used.
-/
namespace OnePatch.Translate
noncomputable section

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set ℂ} {z : ℂ}

omit [CompactSpace X] [NormedSpace ℂ E] in
/-- Joint continuity on a parameter set gives sup-norm continuity. -/
theorem continuous_family {F : ℂ → C(X,E)}
    (h : ContinuousOn (fun p : ℂ × X => F p.1 p.2) (U ×ˢ univ)) :
    ContinuousOn F U := by
  rw [continuousOn_iff_continuous_restrict]
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact h.comp_continuous
    (f := fun p : U × X => (p.1.val,p.2))
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun p => ⟨p.1.property,mem_univ _⟩)

/-- Pointwise complex derivatives with joint continuity suffice.
Only a neighbourhood of the parameter at issue is needed. -/
theorem derivative {F G : ℂ → C(X,E)} (hu : U ∈ 𝓝 z)
    (hd : ∀ w ∈ U, ∀ x, HasDerivAt (fun v => F v x) (G w x) w)
    (hg : ContinuousOn (fun p : ℂ × X => G p.1 p.2) (U ×ˢ univ)) :
    HasDerivAt F (G z) z := by
  have hc : ContinuousAt G z := (continuous_family hg).continuousAt hu
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hev : ∀ᶠ y in 𝓝 z, y ∈ U ∧ ‖G y - G z‖ < ε := by
    refine (eventually_mem_set.mpr hu).and ?_
    simpa only [Metric.mem_ball, dist_eq_norm] using
      (hc.tendsto.eventually (eventually_mem_set.mpr (Metric.ball_mem_nhds (G z) hε)))
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp hev
  filter_upwards [Metric.ball_mem_nhds z hr] with t ht
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro x
  let g : ℂ → E := fun y => F y x - (y-z) • G z x
  have hdg : ∀ y ∈ Metric.ball z r, HasDerivWithinAt g (G y x - G z x) (Metric.ball z r) y := by
    intro y hy
    have hh := (hd y (h hy).1 x).sub (((hasDerivAt_id' y).sub_const z).smul_const (G z x))
    simpa only [one_smul] using hh.hasDerivWithinAt (s := Metric.ball z r)
  have hbound : ∀ y ∈ Metric.ball z r, ‖G y x - G z x‖ ≤ ε := fun y hy =>
    ((G y - G z).norm_coe_le_norm x).trans (h hy).2.le
  have hn := (convex_ball z r).norm_image_sub_le_of_norm_hasDerivWithin_le hdg hbound
    (Metric.mem_ball_self hr) ht
  simpa only [g,sub_self,zero_smul,sub_zero,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,sub_right_comm (F t x) _ (F z x)] using hn

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopologyEither X E]
    (μ : Measure X) [IsFiniteMeasure μ]

/-- The L² translation family on the fixed coordinate set. -/
def family (F : ℂ → C(X,E)) (z : ℂ) := ContinuousMap.toLp 2 μ ℂ (F z)

theorem hasDerivAt {F G : ℂ → C(X,E)} (hu : U ∈ 𝓝 z)
    (hd : ∀ w ∈ U, ∀ x, HasDerivAt (fun v => F v x) (G w x) w)
    (hg : ContinuousOn (fun p : ℂ × X => G p.1 p.2) (U ×ˢ univ)) :
    HasDerivAt (family μ F) (family μ G z) z :=
  (ContinuousMap.toLp (E := E) 2 μ ℂ).hasFDerivAt.comp_hasDerivAt z (derivative hu hd hg)

theorem differentiableOn {F G : ℂ → C(X,E)} (hu : IsOpen U)
    (hd : ∀ w ∈ U, ∀ x, HasDerivAt (fun v => F v x) (G w x) w)
    (hg : ContinuousOn (fun p : ℂ × X => G p.1 p.2) (U ×ˢ univ)) :
    DifferentiableOn ℂ (family μ F) U :=
  fun _ hz => (hasDerivAt μ (hu.mem_nhds hz) hd hg).differentiableAt.differentiableWithinAt

theorem continuousOn {F : ℂ → C(X,E)}
    (hf : ContinuousOn (fun p : ℂ × X => F p.1 p.2) (U ×ˢ univ)) :
    ContinuousOn (family μ F) U :=
  (ContinuousMap.toLp (E := E) 2 μ ℂ).continuous.comp_continuousOn (continuous_family hf)


/-- Only finitely many pointwise derivative identities are needed to
identify the iterated derivative in L². -/
theorem jet {F : ℕ → ℂ → C(X,E)} {j : ℕ} (hu : IsOpen U) (hz : z ∈ U)
    (hd : ∀ i < j, ∀ w ∈ U, ∀ x, HasDerivAt (fun v => F i v x) (F (i+1) w x) w)
    (hg : ∀ i < j, ContinuousOn (fun p : ℂ × X => F (i+1) p.1 p.2) (U ×ˢ univ)) :
    iteratedDeriv j (family μ (F 0)) z = family μ (F j) z := by
  induction j generalizing z with
  | zero => rw [iteratedDeriv_zero]
  | succ j ih =>
    have he : iteratedDeriv j (family μ (F 0)) =ᶠ[𝓝 z] family μ (F j) := by
      filter_upwards [hu.mem_nhds hz] with w hw
      exact ih hw (fun i hi => hd i (Nat.lt_succ_of_lt hi)) (fun i hi => hg i (Nat.lt_succ_of_lt hi))
    rw [iteratedDeriv_succ, he.deriv_eq]
    exact (hasDerivAt μ (hu.mem_nhds hz) (hd j j.lt_succ_self) (hg j j.lt_succ_self)).deriv

/-- Extend a local family by zero for parameters outside U.
Every parameter in U uses the original function, including when U
is chosen to be a neighbourhood of a closed disc. -/
def pack (f : ℂ × X → E) (hf : ContinuousOn f (U ×ˢ univ)) (z : ℂ) : C(X,E) := by
  classical
  exact if hz : z ∈ U then
    ⟨fun x => f (z,x), hf.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨hz, mem_univ x⟩)⟩ else 0

omit [CompactSpace X] [NormedSpace ℂ E] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopologyEither X E] in
theorem pack_apply {f : ℂ × X → E} (hf : ContinuousOn f (U ×ˢ univ)) (hz : z ∈ U) (x : X) :
    pack f hf z x = f (z,x) := by
  simp [pack,hz]

theorem local_derivative {f g : ℂ × X → E} (hu : IsOpen U) (hz : z ∈ U)
    (hf : ContinuousOn f (U ×ˢ univ)) (hg : ContinuousOn g (U ×ˢ univ))
    (hd : ∀ w ∈ U, ∀ x, HasDerivAt (fun v => f (v,x)) (g (w,x)) w) :
    HasDerivAt (family μ (pack f hf)) (family μ (pack g hg) z) z := by
  refine hasDerivAt μ (hu.mem_nhds hz) ?_ ?_
  · intro w hw x
    rw [pack_apply hg hw]
    apply (hd w hw x).congr_of_eventuallyEq
    filter_upwards [hu.mem_nhds hw] with v hv
    exact pack_apply hf hv _
  · exact hg.congr (fun _ hp => pack_apply hg hp.1 _)

section Affine
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {θ : X → Y} {e : Y}

/-- The point x also carries any passive integration variables. -/
def shift (θ : X → Y) (e : Y) (p : ℂ × X) := (p.2, θ p.2 + p.1 • e)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem shift_continuous (hθ : Continuous θ) (e : Y) :
    Continuous (shift θ e) :=
  continuous_snd.prodMk ((hθ.comp continuous_snd).add (continuous_fst.smul continuous_const))

/-- Translate along a complex line from the centre θ(x). Spatial
differentiability is unnecessary for this step. -/
theorem affine_derivative {f : X × Y → E} {D : X × Y → Y →L[ℂ] E}
    {W : Set (X × Y)} (hu : IsOpen U) (hz : z ∈ U)
    (hθ : Continuous θ) (hs : MapsTo (shift θ e) (U ×ˢ univ) W)
    (hf : ContinuousOn f W) (hD : ContinuousOn D W)
    (hd : ∀ p ∈ W, HasFDerivAt (fun y => f (p.1,y)) (D p) p.2) :
    HasDerivAt
      (family μ (pack (f ∘ shift θ e)
        (hf.comp (shift_continuous hθ e).continuousOn hs)))
      (family μ (pack (fun p => D (shift θ e p) e)
        ((hD.comp (shift_continuous hθ e).continuousOn hs).clm_apply continuousOn_const)) z) z := by
  apply local_derivative μ hu hz
  intro w hw x
  have h := hd _ (hs (show (w,x) ∈ U ×ˢ (univ : Set X) from ⟨hw,mem_univ _⟩))
  have hd' : HasDerivAt (fun v : ℂ => θ x + v • e) e w := by
    simpa only [one_smul] using (((hasDerivAt_id' w).smul_const e).const_add (θ x))
  exact h.comp_hasDerivAt w hd'

end Affine

section Norm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [SecondCountableTopologyEither X H]

theorem norm_sq (F : ℂ → C(X,H)) (t : ℂ) :
    ‖family μ F t‖ ^ 2 = ∫ x, ‖F t x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (F t)] with x hx
  change RCLike.re ⟪ContinuousMap.toLp 2 μ ℂ (F t) x, ContinuousMap.toLp 2 μ ℂ (F t) x⟫_ℂ = _
  rw [hx, norm_sq_eq_re_inner (𝕜 := ℂ)]

theorem norm_le (F : ℂ → C(X,H)) (t : ℂ) {M : ℝ} (hM : 0 ≤ M) :
    ‖family μ F t‖ ≤ M ↔ (∫ x, ‖F t x‖ ^ 2 ∂μ) ≤ M^2 := by
  rw [← norm_sq μ F t]
  exact (sq_le_sq₀ (norm_nonneg _) hM).symm


open Metric
variable {R h C₀ M : ℝ}

/-- The diameter and complex disc assumptions are actual integral bounds
on translates. The conclusion controls the translated integral at
height z with an exponent proportional to ‖z‖/h. -/
theorem propagation {F G : ℂ → C(X,H)} (hR : 0 < R) (hh : 0 < h)
    (hC : 0 ≤ C₀) (hM : 0 ≤ M) (hu : IsOpen U) (hr : closedBall 0 R ⊆ U)
    (hd : ∀ w ∈ U, ∀ x, HasDerivAt (fun v => F v x) (G w x) w)
    (hg : ContinuousOn (fun p : ℂ × X => G p.1 p.2) (U ×ˢ univ))
    (diam : ∀ w ∈ closedBall (0:ℂ) R, w.im = 0 → (∫ x, ‖F w x‖^2 ∂μ) ≤ M^2)
    (big : ∀ w ∈ closedBall (0:ℂ) R, (∫ x, ‖F w x‖^2 ∂μ) ≤ (M * Real.exp (C₀/h))^2)
    (hz : z ∈ closedBall (0:ℂ) R) :
    (∫ x, ‖F z x‖^2 ∂μ) ≤ M^2 * Real.exp ((6*C₀/R) * (‖z‖/h)) := by
  have h₁ := Strip.propagation hR hh hC hM ((differentiableOn μ hu hd hg).mono hr)
    (fun w hw he => (norm_le μ F w hM).mpr (diam w hw he))
    (fun w hw => (norm_le μ F w (by positivity)).mpr (big w hw)) hz
  have h₂ := (norm_le μ F z (M := M * Real.exp (3*C₀/R * (‖z‖/h))) (by positivity)).mp h₁
  rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat] at h₂
  convert h₂ using 3
  ring

/-- A scaled L² estimate for actual pointwise radial jets. The constants
are independent of every scale except the fixed analytic radius R
and the coarse growth rate C₀. -/
theorem scaled_jet [CompleteSpace H] (j : ℕ) {F : ℕ → ℂ → C(X,H)}
    (hR : 0 < R) (hh : 0 < h) (hsmall : h ≤ R)
    (hC : 0 ≤ C₀) (hM : 0 ≤ M) (hu : IsOpen U) (hr : closedBall 0 R ⊆ U)
    (hd : ∀ i ≤ j, ∀ w ∈ U, ∀ x, HasDerivAt (fun v => F i v x) (F (i+1) w x) w)
    (hg : ∀ i ≤ j, ContinuousOn (fun p : ℂ × X => F (i+1) p.1 p.2) (U ×ˢ univ))
    (diam : ∀ w ∈ closedBall (0:ℂ) R, w.im = 0 → (∫ x, ‖F 0 w x‖^2 ∂μ) ≤ M^2)
    (big : ∀ w ∈ closedBall (0:ℂ) R, (∫ x, ‖F 0 w x‖^2 ∂μ) ≤ (M * Real.exp (C₀/h))^2) :
    (h^j)^2 * (∫ x, ‖F j 0 x‖^2 ∂μ) ≤
      ((2:ℝ)^(j*(j+1)/2) * (M * Real.exp (3*C₀/R)))^2 := by
  have h₁ := Strip.scaled_jet j hR hh hsmall hC hM
    ((differentiableOn μ hu (hd 0 (Nat.zero_le _)) (hg 0 (Nat.zero_le _))).mono hr)
    (fun w hw he => (norm_le μ (F 0) w hM).mpr (diam w hw he))
    (fun w hw => (norm_le μ (F 0) w (by positivity)).mpr (big w hw))
  rw [jet μ (F := F) hu (hr (mem_closedBall_self hR.le))
    (fun i hi => hd i hi.le) (fun i hi => hg i hi.le)] at h₁
  rw [← norm_sq μ, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h₁ 2

end Norm

end
end OnePatch.Translate

