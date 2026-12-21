import RGaussRate

/-! The low-frequency input for OrderedDecay in its exact scalar form. -/
open MeasureTheory MeasureTheory.Measure Filter Module Real Set
open scoped RealInnerProductSpace

namespace OnePatch.Packets
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
set_option maxHeartbeats 1500000

theorem ordered_low {C M L A B lo tot low v : ℝ} {S : Set E} {K : E → ℂ}
    {n : ℕ} (hn : 1 ≤ n) (hc : 0 < C) (hA : 0 < A) (ha : 15*C ≤ A^2)
    (ha' : 9 * loss K C M L 1 ≤ A^2)
    (hB : 0 ≤ B) (k : ℕ) (hl : lo ≤ B * (1/16)^n) (ht : tot ≤ B * (n:ℝ)^k)
    (hv : 0 ≤ v)
    (h : low ≤ inputCost S C M n * (lo + exp (-(A*n)^2/((n:ℝ)*C)) * tot) +
      loss K C M L (A*n) * v^2) :
    ∃ b l : ℝ, 0 ≤ b ∧ (8+(n:ℝ))*l^2 ≤ 1 ∧ low ≤ b^2 ∧
      b ≤ rateConst S C M B k * (1/3)^n + l*v := by
  let l := √(loss K C M L (A*n))
  let u := rateConst S C M B k * (1/3)^n
  have hu : 0 ≤ u := by unfold u rateConst; positivity
  have hlv : 0 ≤ l*v := mul_nonneg (sqrt_nonneg _) hv
  refine ⟨u + l*v,l,add_nonneg hu hlv,loss_absorb hn hA K C M L ha',?_,le_rfl⟩
  have hh := rate (M := M) S hn hc ha hB k hl ht
  refine h.trans ((add_le_add hh le_rfl).trans ?_)
  change u^2 + loss K C M L (A*n) * v^2 ≤ (u+l*v)^2
  have he : l^2 = loss K C M L (A*n) := Real.sq_sqrt (loss_nonneg _ _ _ _ _)
  rw [← he, ← mul_pow]
  nlinarith only [mul_nonneg hu hlv]

variable {Y : Type*} [MeasurableSpace Y]

theorem parameter_low (μ : Measure Y) [SFinite μ] {C M L A B v : ℝ}
    {S : Set E} [IsFiniteMeasure (volume.restrict S)] {K : E → ℂ} (hk : CutKernel K)
    {n : ℕ} (hn : 1 ≤ n) (hC : 0 < C) (hA : 0 < A) (ha : 15*C ≤ A^2)
    (ha' : 9 * loss K C M L 1 ≤ A^2)
    {p : Y → E → ℝ} {g : Y → E → E} {f : Y → E → ℂ}
    (hd : ∀ y, SlopeCutoff (p y) (g y) C M L)
    (he : ∀ y z, z ∉ S → p y z = -10 ∧ g y z = 0)
    (hc : ∀ y, Continuous (f y)) (hi : ∀ y, Integrable (f y))
    (hf : ∀ y, Integrable (analysis (f y))) (hb : ∀ y, ∃ D, ∀ x, ‖f y x‖ ≤ D)
    (hl : Integrable (fun y => lowMass (4*(A*n)) (f y)) μ)
    (hm : Integrable (fun y => fullMass (f y)) μ)
    (hv : Integrable (fun z : Y × E => ‖attenuate (p z.1) n (f z.1) z.2‖^2) (μ.prod volume))
    (ht : Integrable (fun z : Y × E => band (A*n) (attenuate (p z.1) n (f z.1)) z.2)
      (μ.prod volume))
    (hB : 0 ≤ B) (k : ℕ)
    (hlow : (∫ y, lowMass (4*(A*n)) (f y) ∂μ) ≤ B * (1/16)^n)
    (hall : (∫ y, fullMass (f y) ∂μ) ≤ B * (n:ℝ)^k)
    (hv₀ : 0 ≤ v)
    (hve : (∫ z : Y × E, ‖attenuate (p z.1) n (f z.1) z.2‖^2 ∂μ.prod volume) ≤ v^2) :
    ∃ b l : ℝ, 0 ≤ b ∧ (8+(n:ℝ))*l^2 ≤ 1 ∧
      (∫ z : Y × E, band (A*n) (attenuate (p z.1) n (f z.1)) z.2 ∂μ.prod volume) ≤ b^2 ∧
      b ≤ rateConst S C M B k * (1/3)^n + l*v := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  apply ordered_low hn hC hA ha ha' hB k hlow hall hv₀
  exact (integrated μ hn' (mul_pos hA hn') hk hd he hc hi hf hb hl hm hv ht).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hve (loss_nonneg _ _ _ _ _)))

end
end OnePatch.Packets
