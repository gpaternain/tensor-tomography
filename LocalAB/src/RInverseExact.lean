import RTotal
import Mathlib.Data.Nat.Choose.Sum

/-! The inverse and the extraction split on the common Schwartz slab.
All sums are identities in Test E with the unmodified filterOp. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 185000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*} (w : Setting Ψ)


theorem Acts.pow {P : Family E Ψ} {a : Setting Ψ → Phase E → ℝ}
    (h : Acts P a) (m : ℕ) : Acts (P^m) (fun w z => (a w z)^m) := by
  induction m with
  | zero => simp only [pow_zero]; exact Acts.one
  | succ m ih => simp only [pow_succ]; exact ih.mul h

theorem Binv_pow_acts (m : ℕ) :
    Acts ((Binv E Ψ)^m) (fun w z => ((bb w z)⁻¹)^m) := B_inv_acts.pow _

def inverseWeight (j : ℕ) : ℝ := gap w ^ j * (w.N.choose j : ℝ)

theorem inverseWeight_nonneg (j : ℕ) : 0 ≤ inverseWeight w j :=
  mul_nonneg (pow_nonneg (gap_nonneg w) _) (Nat.cast_nonneg _)

theorem inverse_scalar (b : ℝ) (k : ℕ) (hb : b ≠ 0) :
    (∑ j ∈ Finset.range (w.N+1), inverseWeight w j * (b⁻¹)^(j+k)) =
      (b⁻¹)^k * ((b+gap w) * b⁻¹)^w.N := by
  rw [add_mul,mul_inv_cancel₀ hb,add_comm (1:ℝ),add_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [inverseWeight,pow_add,mul_pow,one_pow]
  ring

def inversePiece (j : ℕ) (f : Test E) :=
  inverseWeight w j • action w ((Binv E Ψ)^(j+8)) f

theorem rep_piece (j : ℕ) (f : Test E) (z : Phase E) :
    rep (inversePiece w j f) z =
      (inverseWeight w j * ((bb w z)⁻¹)^(j+8)) • rep f z := by
  rw [inversePiece,map_smul,SchwartzMap.smul_apply,Binv_pow_acts _ w f z,smul_smul]

theorem rep_finsum (I : Finset ℕ) (f : ℕ → Test E) (z : Phase E) :
    rep (∑ j ∈ I, f j) z = ∑ j ∈ I, rep (f j) z := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert j I hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj,map_add,SchwartzMap.add_apply,ih]

theorem recover_formula (f : Test E) :
    action w (recoverOp E Ψ) f =
      ∑ j ∈ Finset.range (w.N+1), inversePiece w j f := by
  apply test_ext
  intro z
  rw [recover_acts w f z,rep_finsum]
  simp_rw [rep_piece]
  rw [← Finset.sum_smul,inverse_scalar w _ _ (zero_lt_one.trans_le (bb_ge w z)).ne']
  rfl

theorem inverse_formula (u : Test E) :
    u = ∑ j ∈ Finset.range (w.N+1),
      (gap w ^ j * (w.N.choose j : ℝ)) •
      action w ((Binv E Ψ)^(j+8)) (action w (filterOp E Ψ) u) := by
  refine Eq.trans ?_ (recover_formula w (action w (filterOp E Ψ) u))
  apply test_ext
  intro z
  rw [recover_acts w _ z,filter_acts w u z,smul_smul,mul_comm,reciprocal_eq,one_smul]
end
end OnePatch.Angular.Calculus.Realization
