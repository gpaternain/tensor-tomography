import RInverseMoment

/-! Uniform mixed angular derivative bounds at every retained order,
measured with the actual frequency operators of RFrequency. -/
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


def angleWord (L : List (Index E)) (v : Test E) :=
  L.foldr (fun i y => action w (dirs etaProj i) y) v

theorem angleWord_rep (L : List (Index E)) (v : Test E) (z : Phase E) :
    ‖rep (angleWord w L v) z‖ ≤ ‖z.2.2‖^L.length * ‖rep v z‖ := by
  induction L with
  | nil => simp [angleWord]
  | cons i L ih =>
    change ‖rep (action w (freqDir (component i etaProj)) (angleWord w L v)) z‖ ≤ _
    rw [freqDir_apply,norm_smul,norm_mul,Complex.norm_I,one_mul,List.length_cons,pow_succ',mul_assoc]
    have h := norm_inner_le_norm (𝕜 := ℝ) (stdOrthonormalBasis ℝ E i) (etaProj z)
    rw [OrthonormalBasis.norm_eq_one,one_mul] at h
    exact mul_le_mul h ih (norm_nonneg _) (norm_nonneg _)

omit [FiniteDimensional ℝ E] [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] [InnerProductSpace ℝ E] in
theorem angleWord_cost (z : Phase E) {j m : ℕ} (hj : j ≤ 2*m) :
    (s w)^(2*m-j) * ‖z.2.2‖^j ≤ ll w z ^ m := by
  have hs := zero_lt_one.trans_le (s_one w)
  have hl := zero_lt_one.trans_le (ll_ge w z)
  have h₁ : s w ≤ Real.sqrt (ll w z) :=
    (Real.le_sqrt hs.le hl.le).mpr (le_add_of_nonneg_right (sq_nonneg _))
  have h₂ : ‖z.2.2‖ ≤ Real.sqrt (ll w z) :=
    (Real.le_sqrt (norm_nonneg _) hl.le).mpr (le_add_of_nonneg_left (sq_nonneg _))
  calc
    _ ≤ Real.sqrt (ll w z)^(2*m-j) * Real.sqrt (ll w z)^j := by gcongr
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel hj,pow_mul,Real.sq_sqrt hl.le]

theorem angleWord_le (L : List (Index E)) (v : Test E) {m : ℕ} (hj : L.length ≤ 2*m) :
    (s w)^(2*m-L.length) * ‖angleWord w L v‖ ≤ ‖regularizer w m v‖ := by
  have hs := zero_lt_one.trans_le (s_one w)
  have hc := pow_nonneg hs.le (2*m-L.length)
  rw [← Real.norm_of_nonneg hc,← norm_smul]
  refine (rep_norm_le _ (regularizer w m v) zero_le_one ?_).trans_eq (one_mul _)
  intro z _
  rw [map_smul,SchwartzMap.smul_apply,norm_smul,Real.norm_of_nonneg hc,
    regularizer_eval,norm_smul,Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans (ll_ge w z)) m),
    one_mul]
  apply (mul_le_mul_of_nonneg_left (angleWord_rep w L v z) hc).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (angleWord_cost w z hj) (norm_nonneg _)

theorem kept_derivatives (d : ℝ) (L : List (Index E)) (u : Test E)
    (hL : L.length ≤ 2 * ⌈d * (w.N:ℝ)⌉₊) :
    ‖angleWord w L (inverseApprox w d u)‖ ≤
      (256^w.N * s w ^ L.length) * ‖action w (filterOp E Ψ) u‖ := by
  have hs := zero_lt_one.trans_le (s_one w)
  have h (j : ℕ) (hj : j ∈ keep w d) : ⌈d * (w.N:ℝ)⌉₊ ≤ j :=
    Nat.ceil_le.mpr (Finset.mem_filter.mp hj).2
  apply le_of_mul_le_mul_left _ (pow_pos hs (2 * ⌈d * (w.N:ℝ)⌉₊ - L.length))
  refine (angleWord_le w L _ hL).trans ((kept_moment w d _ h u).trans_eq ?_)
  have he : s w ^ (2 * ⌈d * (w.N:ℝ)⌉₊) =
      s w ^ (2 * ⌈d * (w.N:ℝ)⌉₊ - L.length) * s w ^ L.length := by
    rw [← pow_add,Nat.sub_add_cancel hL]
  rw [he]
  ring
end
end OnePatch.Angular.Calculus.Realization
