import FourierBracket

namespace OnePatch.Angular.Calculus
open Filter
noncomputable section

variable {Ω R D : Type*} [Ring R] [AddCommGroup D]
open ProductRule
set_option maxHeartbeats 1500000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem SlopeTest.normalized (T : SlopeTest R D E) {W₀ V : R} {N : ℕ} {κ s t : ℝ}
    (hk : 0 ≤ κ) (hs : 1 ≤ s) (hw : T.Symbol W₀ (slopeW N κ s t))
    (hv : T.Symbol V (fun x => (slopeW N κ s t x)⁻¹)) (i j k : E) :
    let r : E → Rational ℝ := slopeR N κ s t
    T.Symbol (q₁ W₀ V (T.q i)) (fun x => (r x).first (slopeD t x i)) ∧
    T.Symbol (q₂ W₀ V (T.q i) (T.q j)) (fun x =>
      (r x).second (slopeD t x i) (slopeD t x j) (slopeDD t i j)) ∧
    T.Symbol (q₃ W₀ V (T.q i) (T.q j) (T.q k)) (fun x =>
      (r x).third (slopeD t x i) (slopeD t x j) (slopeD t x k)
        (slopeDD t i j) (slopeDD t i k) (slopeDD t j k)) := by
  have a := T.diff i hw (by
    intro x
    exact (scalar_weight_deriv N hk (fun z => slopeB_pos hs t (x + z • i))
      (slope_first s t x i)).differentiableAt)
  have b := T.diff j a (by
    intro x
    simp_rw [slopeW_first N t hk hs]
    exact (scalar_weight_second N hk (fun z => slopeB_pos hs t (x + z • j))
      (slope_first s t x j) (slope_second t x i j)).differentiableAt)
  have c := T.diff k b (by
    intro x
    simp_rw [slopeW_second N t hk hs]
    exact (scalar_weight_third N hk (fun z => slopeB_pos hs t (x + z • k))
      (slopeDD t i j) (slope_first s t x k) (slope_second t x i k)
      (slope_second t x j k)).differentiableAt)
  have l (x : E) := slopeW_quotients N t hk hs x i j k
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simp_rw [← fun x => (l x).1, div_eq_mul_inv]
    exact T.prod a hv
  · simp_rw [← fun x => (l x).2.1, div_eq_mul_inv]
    exact T.prod b hv
  · simp_rw [← fun x => (l x).2.2, div_eq_mul_inv]
    exact T.prod c hv

end
end OnePatch.Angular.Calculus
