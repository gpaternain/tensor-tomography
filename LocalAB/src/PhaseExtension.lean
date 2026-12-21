import RationalPhase

/-! A concrete smooth substitute for the reciprocal away from a small
disk. This removes the extension hypothesis for the rational phase. -/
namespace OnePatch.Physical
open Concrete MeasureTheory Curvature Complex Metric
open scoped ContDiff
noncomputable section

theorem smooth_reciprocal {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧ ∀ z : ℂ, ε ≤ ‖z‖ → f z = z⁻¹ := by
  let b : ContDiffBump (0:ℂ) := ⟨ε/2, ε, by positivity, by linarith⟩
  let g := fun z => ((1-b z:ℝ):ℂ)
  have hg : ContDiff ℝ ∞ g :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub b.contDiff)
  refine ⟨fun z => g z * z⁻¹, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro z
    by_cases hz : z = 0
    · subst z
      apply (contDiffAt_const (𝕜 := ℝ) (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [b.eventuallyEq_one_of_mem_ball (mem_ball_self b.rIn_pos)] with y hy
      change b y = 1 at hy
      simp [g,hy]
    · exact hg.contDiffAt.mul (contDiffAt_inv ℝ hz)
  · intro z hz
    have hb : b z = 0 := b.zero_of_le_dist (by rw [dist_zero_right]; exact hz)
    simp [g,hb]

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] {μ : Measure X} {Ω : Set X}
  [Fintype ι] [DecidableEq ι] {a : Coordinates ι (mult μ Ω)}

theorem rational_real_part {r E d φ : Coef X} {ε : ℝ} (a : Coordinates ι (mult μ Ω))
    (u₀ : ι → ℝ) (d₀ q : ℝ) (ha : Straight a) (ho : IsOpen Ω)
    (hr : HolSlope a r) (hE : HolSlope a E) (hd : HolSlope a d)
    (hε : 0 < ε) (hne : ∀ x ∈ Ω, ε ≤ ‖(denominator a d u₀ d₀).val x‖)
    (hφ : ∀ x ∈ Ω, φ.val x =
      ((r.val x)^2 / ((denominator a d u₀ d₀).val x)^4 + (q:ℂ)*(penalty a r E).val x).re) :
    PluriOn a φ := by
  obtain ⟨f,hf,he⟩ := smooth_reciprocal hε
  let D := denominator a d u₀ d₀
  let F : Coef X := ⟨fun x => r.val x ^ 2 * f (D.val x) ^ 4,
    ((coeff_smooth r).pow 2).mul ((hf.comp (coeff_smooth D)).pow 4)⟩
  have hF (x) (hx : x ∈ Ω) : F.val x = r.val x ^ 2 / (D.val x)^4 := by
    change r.val x ^ 2 * f (D.val x) ^ 4 = _
    rw [he _ (hne x hx), inv_pow, div_eq_mul_inv]
  apply rational_pluri a u₀ d₀ q ha ho hr hE hd
    (fun x hx => norm_pos_iff.mp (hε.trans_le (hne x hx))) F hF
  intro x hx
  rw [hF x hx]
  exact hφ x hx

end
end OnePatch.Physical
