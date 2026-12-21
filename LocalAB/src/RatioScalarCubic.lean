import RatioScalarCommute

/-! The normalized commutators of the cubic product rule for the
literal weight W. The explicit factors absorb the Fourier convention. -/
namespace OnePatch.Angular.Calculus.SymbolAction
noncomputable section
set_option maxHeartbeats 1700000

variable {E D R : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup D] [Ring R] {act : R →+* AddMonoid.End D} {π : D →+ (E → ℂ)}
    {c : ℂ} {X : E → R} {P V : R} {κ s t : ℝ} {N : ℕ}

theorem normalized_commutators (hκ : 0 ≤ κ) (hs : 1 ≤ s)
    (h : Coordinates act π c X) (hp : Represents act π P 1 (slopeW N κ s t))
    (hv : Represents act π V 1 (fun y => (slopeW N κ s t y)⁻¹)) (i j k : E) :
    let r := slopeR N κ s t
    Represents act π (ProductRule.q₁ P V (X i)) (-c)
      (fun y => (r y).first (slopeD t y i)) ∧
    Represents act π (ProductRule.q₂ P V (X i) (X j)) ((-c)^2)
      (fun y => (r y).second (slopeD t y i) (slopeD t y j) (slopeDD t i j)) ∧
    Represents act π (ProductRule.q₃ P V (X i) (X j) (X k)) ((-c)^3)
      (fun y => (r y).third (slopeD t y i) (slopeD t y j) (slopeD t y k)
        (slopeDD t i j) (slopeDD t i k) (slopeDD t j k)) := by
  have h₁ := commute h hp i (by
    intro y
    exact (scalar_weight_deriv N hκ (fun z => slopeB_pos hs t (y + z • i))
      (slope_first s t y i)).differentiableAt)
  have h₂ := commute h h₁ j (by
    intro y
    simp_rw [slopeW_first N t hκ hs]
    exact (scalar_weight_second N hκ (fun z => slopeB_pos hs t (y + z • j))
      (slope_first s t y j) (slope_second t y i j)).differentiableAt)
  have h₃ := commute h h₂ k (by
    intro y
    simp_rw [slopeW_second N t hκ hs]
    exact (scalar_weight_third N hκ (fun z => slopeB_pos hs t (y + z • k))
      (slopeDD t i j) (slope_first s t y k) (slope_second t y i k)
      (slope_second t y j k)).differentiableAt)
  have hq := fun y => slopeW_quotients N t hκ hs y i j k
  dsimp only at hq ⊢
  refine ⟨?_, ?_, ?_⟩
  · have e := normalize h₁ hv
    rw [mul_one, funext (fun y => (hq y).1)] at e
    exact e
  · have e := normalize h₂ hv
    rw [mul_one, ← sq, funext (fun y => (hq y).2.1)] at e
    exact e
  · have e := normalize h₃ hv
    rw [show -c * (-c * (-c * 1)) = (-c)^3 by ring, funext (fun y => (hq y).2.2)] at e
    exact e

end
end OnePatch.Angular.Calculus.SymbolAction
