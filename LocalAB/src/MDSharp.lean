import MDInner
import MDShift

/-! Dimension-free separator via the sum of squared components of the gradient. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 7000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*}


variable {U : (Family E Ψ)ˣ}

omit [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
private theorem sum_gradient (g : E) (n : ℕ) (a : ℂ) :
    (∑ i : Index E, ‖((n * ⟪g,stdOrthonormalBasis ℝ E i⟫ : ℝ):ℂ) * a‖^2) =
      (n:ℝ)^2 * ‖g‖^2 * ‖a‖^2 := by
  have h : (∑ i : Index E, ⟪g,stdOrthonormalBasis ℝ E i⟫^2) = ‖g‖^2 := by
    rw [← real_inner_self_eq_norm_sq, ← (stdOrthonormalBasis ℝ E).sum_inner_mul_inner g g]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq,real_inner_comm (stdOrthonormalBasis ℝ E i) g]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,← Finset.sum_mul,
    ← Finset.mul_sum,h]

theorem physical_separator_sharp {p : Setting Ψ → ℝ × E → E → ℝ}
    {g : Setting Ψ → ℝ × E → E → E}
    (hU : ∀ w, Multiplies w U (p w))
    (hp : ∀ w y q, HasFDerivAt (p w y) (innerSL ℝ (g w y q)) q)
    (w : Setting Ψ) (hg : ∀ y q, 4 * ‖g w y q‖^2 ≤ w.A^2) :
    Separator U w := by
  refine ⟨Multiplies.commute_exp hU,?_,?_⟩
  · intro i
    apply physical_symmetric
    intro r
    exact ⟨fun y q => r.N * ⟪g r y q,stdOrthonormalBasis ℝ E i⟫,
      (hU r).shift_formula (hp r) i⟩
  intro v
  let f := fun i : Index E => action w (shiftDir U i) v
  let F := fun i (z : (ℝ × E) × E) => ‖physical (f i) z.1 z.2‖^2
  have hi : ∀ i ∈ Finset.univ, Integrable (F i) (volume.prod volume) :=
    fun i _ => physical_sq_int (f i)
  change 4 * (∑ i : Index E, ‖f i‖^2) ≤ _
  simp_rw [(physical_match _).exact_norm]
  rw [← Finset.mul_sum,← integral_finset_sum _ hi,
    mul_left_comm, mul_left_comm (s w ^ 2),← integral_const_mul,← integral_const_mul (s w ^ 2)]
  refine mul_le_mul_of_nonneg_left (integral_mono
    ((integrable_finset_sum _ hi).const_mul 4)
    ((physical_sq_int v).const_mul (s w ^ 2)) ?_) (jac_pos _).le
  intro z
  simp only [F,f,(hU w).shift_formula (hp w),sum_gradient,s,mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_right (hg z.1 z.2)
    (by positivity : 0 ≤ (w.N:ℝ)^2 * ‖physical v z.1 z.2‖^2)]

end
end OnePatch.Angular.Calculus.Realization
