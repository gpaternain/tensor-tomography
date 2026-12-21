import RInverseExact
import Extraction

/-! A single discarded fraction suffices uniformly for every slab and
every localized norm bound for the separated resolvent powers. -/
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


def keep (d : ℝ) :=
  (Finset.range (w.N + 1)).filter (fun j : ℕ => d * w.N ≤ (j:ℝ))

def discard (d : ℝ) :=
  (Finset.range (w.N + 1)).filter (fun j : ℕ => (j:ℝ) < d * w.N)

def inverseApprox (d : ℝ) (u : Test E) :=
  ∑ j ∈ keep w d, inversePiece w j (action w (filterOp E Ψ) u)

theorem inverseApprox_error (d : ℝ) (u : Test E) :
    u - inverseApprox w d u = ∑ j ∈ discard w d, inversePiece w j (action w (filterOp E Ψ) u) := by
  apply sub_eq_iff_eq_add.mpr
  apply (inverse_formula w u).trans
  unfold inverseApprox keep discard
  simpa only [not_lt] using (Finset.sum_filter_add_sum_filter_not
    (Finset.range (w.N+1)) (fun j : ℕ => (j:ℝ) < d*w.N)
    (fun j => inversePiece w j (action w (filterOp E Ψ) u))).symm

theorem piece_cost (j : ℕ) :
    inverseWeight w j * (2 / (s w)^2)^(j+8) ≤
      (2:ℝ)^8 * (510^j * w.N.choose j) := by
  have hs := zero_lt_one.trans_le (s_one w)
  have ht : gap w * (2 / (s w)^2) = 510 := by
    rw [gap]
    field_simp
    ring
  have h₁ : 2 / (s w)^2 ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ (s_one w))
  rw [inverseWeight,pow_add,mul_mul_mul_comm,← mul_pow,ht]
  calc
    _ ≤ (510:ℝ)^j * (w.N.choose j * (2:ℝ)^8) := by gcongr
    _ = _ := by ring

theorem discarded_rate {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < 1/2 ∧ ∀ w : Setting Ψ,
      (∑ j ∈ discard w d, (510:ℝ)^j * (w.N.choose j : ℝ)) ≤ Real.exp (ε*w.N) := by
  obtain ⟨d,hd,hd',h⟩ := Extraction.binomial_small_loss (by norm_num : (0:ℝ) ≤ 510) hε
  exact ⟨d,hd,hd',fun w => h w.N⟩

theorem action_smul_real (R : Family E Ψ) (c : ℝ) (v : Test E) :
    action w R (c • v) = c • action w R v := map_smul (R w).val.1 c v

theorem inverseApprox_local (u : Test E) (R : Family E Ψ) {d K : ℝ} (hK : 0 ≤ K)
    (hp : ∀ j ∈ discard w d,
      ‖action w R (action w ((Binv E Ψ)^(j+8)) (action w (filterOp E Ψ) u))‖ ≤
        (2 / (s w)^2)^(j+8) * K) :
    ‖action w R (u - inverseApprox w d u)‖ ≤
      (∑ j ∈ discard w d, (510:ℝ)^j * (w.N.choose j : ℝ)) * ((2:ℝ)^8*K) := by
  rw [inverseApprox_error,map_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j hj
  rw [inversePiece,action_smul_real,norm_smul,Real.norm_of_nonneg (inverseWeight_nonneg w j)]
  refine (mul_le_mul_of_nonneg_left (hp j hj) (inverseWeight_nonneg w j)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (piece_cost w j) hK).trans_eq (by ring)
end
end OnePatch.Angular.Calculus.Realization
