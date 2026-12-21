import MIReal
import MBDerivative
import MBReal
import MLLimit

/-! An exponential local L² approximation by profiles dominated in frequency.
No analytic regularity is assumed of the target or the approximants. -/
namespace OnePatch.Midpoint
open MeasureTheory Metric Filter OnePatch.Physical.Geometry.Contour
open scoped Topology
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
variable {p : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

def trace (u : (Fin p → ℝ) → H) (x : Fin p → ℝ) := bandIntegral u (realAngles x)

def HolomorphicTrace (u : (Fin p → ℝ) → H) : Prop :=
  ∃ (f : (Fin p → ℂ) → H) (r : ℝ), 0 < r ∧ DifferentiableOn ℂ f (ball 0 r) ∧
    ∀ᶠ x in 𝓝 0, f (realAngles x) = u x

theorem trace_lip {u v : (Fin p → ℝ) → H} {M : (Fin p → ℝ) → ℝ}
    (hu : Integrable u) (hv : Integrable v) (hm : Integrable (fun η => ‖η‖ * M η))
    (hu' : ∀ η, ‖u η‖ ≤ M η) (hv' : ∀ η, ‖v η‖ ≤ M η) (x y : Fin p → ℝ) :
    ‖(trace v x - trace u x) - (trace v y - trace u y)‖ ≤
      (2 * p * (∫ η, ‖η‖ * M η)) * ‖x-y‖ := by
  rw [sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ?_
  have aux (w : (Fin p → ℝ) → H) (hw : Integrable w) (h : ∀ η, ‖w η‖ ≤ M η) :
      ‖trace w x - trace w y‖ ≤ p * (∫ η, ‖η‖ * M η) * ‖x-y‖ :=
    band_lip_of_majorant hw hm (fun η => mul_le_mul_of_nonneg_left (h η) (norm_nonneg _)) x y
  linarith [aux v hv hv',aux u hu hu']

theorem analytic_of_profiles [CompleteSpace H] {u : (Fin p → ℝ) → H}
    {M : (Fin p → ℝ) → ℝ} {D τ r B : ℝ}
    (hd : 0 < D) (ht : 0 < τ) (hr : 0 < r) (hb : 0 ≤ B)
    (hu : Integrable u) (hu' : ∀ η, ‖u η‖ ≤ M η)
    (hm : Integrable M) (hm' : Integrable (fun η => ‖η‖ * M η))
    (h : ∀ᶠ n : ℕ in atTop, ∃ v : (Fin p → ℝ) → H, Integrable v ∧
      (∀ η, ‖v η‖ ≤ M η) ∧ (∀ η, D*n < ‖η‖ → ‖v η‖ ≤ Real.exp (-τ*n) * M η) ∧
      IntegrableOn (fun y => ‖trace v y - trace u y‖^2) (ball 0 r) ∧
      (∫ y in ball 0 r, ‖trace v y - trace u y‖^2) ≤ B * Real.exp (-2*τ*n)) :
    HolomorphicTrace (trace u) := by
  have hm0 (η) : 0 ≤ M η := (norm_nonneg _).trans (hu' η)
  have hL : 0 ≤ 2 * p * (∫ η, ‖η‖ * M η) :=
    mul_nonneg (by positivity) (integral_nonneg fun η => mul_nonneg (norm_nonneg _) (hm0 η))
  obtain ⟨C,σ,hc,hs,hst,bnd⟩ := real_interpolation (volume : Measure (Fin p → ℝ)) H hr ht hL hb
  let T := ∫ η, M η
  have hT : 0 ≤ T := integral_nonneg hm0
  let b := p*D*(r/2)
  have haux : ∀ᶠ n : ℕ in atTop, ∃ F : (Fin p → ℂ) → H,
      DifferentiableOn ℂ F (ball 0 (r/2)) ∧
      (∀ z ∈ ball 0 (r/2), ‖F z‖ ≤ (T+C)*Real.exp (b*n)) ∧
      (∀ x ∈ ball 0 (r/2), ‖F (realAngles x) - trace u x‖ ≤ (T+C)*Real.exp (-σ*n)) := by
    filter_upwards [h] with n hn
    obtain ⟨v,hv,hv',htail,hi,herr⟩ := hn
    have near := bnd n (by positivity) _ (trace_lip hu hv hm' hu' hv') hi herr
    let f := (closedBall 0 (D*n)).indicator v
    have hf : Integrable f := hv.indicator measurableSet_closedBall
    have supp : ∀ η, D*n < ‖η‖ → f η = 0 := by
      intro η hη
      exact Set.indicator_of_not_mem (by simpa only [mem_closedBall,dist_zero_right,not_le] using hη) _
    have hd' : 0 ≤ D*n := by positivity
    refine ⟨bandIntegral f,(band_differentiable hd' hf supp).differentiableOn,?_,?_⟩
    · intro z hz
      rw [mem_ball,dist_zero_right] at hz
      refine (band_growth hd' hf supp hz.le).trans ?_
      have hsum : (∫ η, ‖f η‖) ≤ T := by
        apply integral_mono hf.norm hm
        intro η
        by_cases hη : η ∈ closedBall (0 : Fin p → ℝ) (D*n)
        · simpa [f,hη] using hv' η
        simpa [f,hη] using hm0 η
      rw [show (p:ℝ)*(D*n)*(r/2) = b*n by unfold b; ring]
      exact mul_le_mul_of_nonneg_right (hsum.trans (le_add_of_nonneg_right hc.le)) (by positivity)
    intro x hx
    rw [add_mul]
    have tri := dist_triangle (bandIntegral f (realAngles x)) (trace v x) (trace u x)
    simp only [dist_eq_norm] at tri
    refine tri.trans (add_le_add ?_ (near x hx))
    refine (band_tail hv (Real.exp_pos _).le hm hm0 htail x).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hst) (by positivity))) hT
  obtain ⟨N,hN⟩ := eventually_atTop.1 haux
  choose F hF using hN
  let G := fun n : ℕ => F (max N n) (le_max_left _ _)
  refine analytic_limit (F := G) (C := T+C) (b := b) (a := σ) (R := r/2)
    (by positivity) (by positivity) hs (by unfold b; positivity) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have eq : G n = F n hn := by
    unfold G
    exact congrArg (fun t : {m : ℕ // N ≤ m} => F t.val t.property)
      (show (⟨max N n,le_max_left _ _⟩ : {m : ℕ // N ≤ m}) = ⟨n,hn⟩ from Subtype.ext (max_eq_right hn))
  rw [eq]
  exact hF n hn

end
end OnePatch.Midpoint
