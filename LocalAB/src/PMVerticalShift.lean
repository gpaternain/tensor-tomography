import PMVertical
import MDShift

/-! The vertical bound for N times a compactly supported scalar coefficient.
The cutoff may depend on the chosen radius and weight. Derivative costs
depending on these data are absorbed by increasing A afterwards. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Real
open scoped RealInnerProductSpace ContDiff ENat
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6400

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*}


def reflected (a : ℝ × E → E → ℝ) (y : ℝ × E) (q : E) : ℂ :=
  (a y ((2 * π) • -q) : ℂ)

/-- The constants may depend on the pair (radius, weight), independently
of the large parameter and the number of iterations. -/
structure ReflectedBounds (a : Setting Ψ → ℝ × E → E → ℝ) (S : Set E) : Prop where
  compact : IsCompact S
  measurable : ∀ w, StronglyMeasurable (uncurry (reflected (a w)))
  bounds : ∀ m : ℕ, ∃ K : ∀ ε, Ψ ε → ℝ, ∀ᶠ w in Setting.tail Ψ, ∀ᵐ y ∂volume,
    ContDiff ℝ ∞ (reflected (a w) y) ∧ tsupport (reflected (a w) y) ⊆ S ∧
      ∀ n ≤ m, ∀ q ∈ S, ‖iteratedFDeriv ℝ n (reflected (a w) y) q‖ ≤ K w.radius w.weight

theorem ScalarAction.vertical_count {Q : Family E Ψ}
    {a : Setting Ψ → ℝ × E → E → ℝ} {S : Set E}
    (hQ : ∀ w, ScalarAction w Q (fun y q => w.N * a w y q))
    (ha : ReflectedBounds a S) :
    Vertical (scale E Ψ) 1 1 Q := by
  refine ScalarAction.vertical (d := 1) (r := 1) (f := fun w y q => w.N * a w y q)
    (c := fun _ _ => 0) (a := fun w y q => w.A⁻¹ • reflected (a w) y q)
    hQ ?_ ?_ ha.compact ?_
  · intro w y q
    have hp : 0 < w.A := lt_of_lt_of_le (by norm_num) w.large
    dsimp only
    rw [zero_add,pow_one,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,s,
      mul_right_comm,mul_inv_cancel₀ hp.ne',one_mul,Complex.ofReal_mul]
    rfl
  · intro w
    simp only [zero_add]
    exact stronglyMeasurable_const.smul (ha.measurable w)
  · intro m
    obtain ⟨K,hK⟩ := ha.bounds m
    refine ⟨1,?_⟩
    filter_upwards [hK,Setting.absorb_cutoff K] with w hw hk
    have hp : 0 < w.A := lt_of_lt_of_le (by norm_num) w.large
    filter_upwards [hw] with y hy
    rw [one_mul,pow_one,norm_zero]
    refine ⟨w.positive.le,hy.1.const_smul _,(tsupport_smul_subset_right
      (fun _ => w.A⁻¹) (reflected (a w) y)).trans hy.2.1,?_⟩
    intro n hn q hq
    rw [iteratedFDeriv_const_smul_apply'
      (hy.1.of_le (WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top))).contDiffAt]
    refine (norm_smul_le (w.A⁻¹) (iteratedFDeriv ℝ n (reflected (a w) y) q)).trans ?_
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hp.le),← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right (hy.2.2 n hn q hq) hp.le).trans hk

theorem Multiplies.vertical_shift {U : (Family E Ψ)ˣ}
    {p : Setting Ψ → ℝ × E → E → ℝ} {g : Setting Ψ → ℝ × E → E → E}
    (hU : ∀ w, Multiplies w U (p w))
    (hg : ∀ w y q, HasFDerivAt (p w y) (innerSL ℝ (g w y q)) q)
    (i : Index E) {S : Set E}
    (ha : ReflectedBounds (fun w y q => ⟪g w y q,stdOrthonormalBasis ℝ E i⟫) S) :
    Vertical (scale E Ψ) 1 1 (shiftDir U i) :=
  ScalarAction.vertical_count (fun w => (hU w).shift_formula (hg w) i) ha

end
end OnePatch.Angular.Calculus.Realization
