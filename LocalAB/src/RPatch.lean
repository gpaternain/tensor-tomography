import RWeightedDecay

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

open OnePatch.Packets
set_option maxRecDepth 6500
set_option maxHeartbeats 4500000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
variable {Ψ : ℝ → Type*} {C : Coefficients E Ψ}
    {U : (Family E Ψ)ˣ} {P F χ D : Family E Ψ}

/-- The threshold is independent of N. Only one unfiltered u is used
as N varies. The already proved low-frequency bound is internal. -/
theorem patch_decay (h : Shift C (conjugate U))
    (hp : Cutoff C.letters (χ*P))
    (hc : Correction C.letters (shifted (conjugate U)) (χ*conjugate U F))
    (hP : filterOp E Ψ * P * recoverOp E Ψ = P+F)
    (hχ : χ * ↑U = ↑U * χ) (hD : bracket (transport E Ψ+χ*P) ↑U = ↑U * D) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε, ∀ he : 0 < ε, ε < ρ → ∀ ψ : Ψ ε,
      ∀ c M L : ℝ, 0 < c → ∃ A₀ : ℝ, 9 ≤ A₀ ∧ ∀ A, A₀ ≤ A →
      ∀ (u : Test E) (S : Set E) [IsFiniteMeasure (volume.restrict S)] (K : ℝ),
      ∃ H : ℝ, 0 ≤ H ∧ ∀ N, ∀ hn : 1 ≤ N, ∀ hA : 9 ≤ A,
      let w : Setting Ψ := ⟨ε,ψ,A,N,he,hA,hn⟩
      ∀ (p : ℝ × E → E → ℝ) (g : ℝ × E → E → E),
      (∀ y, SlopeCutoff (p y) (g y) c M L) →
      (∀ y z, z ∉ S → p y z = -10 ∧ g y z = 0) →
      MatchesWeight U w u p →
      ‖action w (forcing U P χ D) u‖ ≤ K * (1/3)^N →
      ‖weighted U w u‖ ≤ H * (1/2)^N := by
  obtain ⟨ρ,hρ,r⟩ := h.decay hp hc
  obtain ⟨k,hk⟩ := cutKernel_exists E
  refine ⟨ρ,hρ,?_⟩
  intro ε he hε ψ c M L hpos
  obtain ⟨a,ha,r'⟩ := r ε he hε ψ
  refine ⟨max a (max (15*c) (9*loss k c M L 1)),ha.trans (le_max_left ..),?_⟩
  intro A hA u S _ K
  obtain ⟨haA,hl⟩ := max_le_iff.mp hA
  have hsq : A ≤ A^2 := by nlinarith [ha.trans haA]
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hl.trans hsq)
  let R := rateConst S c M (fixedCost A u) 32
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  let J := max K R
  have hJ : 0 ≤ J := hR.trans (le_max_right ..)
  refine ⟨3*J,by positivity,?_⟩
  intro N hn hA' w p g hd ht hm ho
  obtain ⟨b,l,hb,hl',hlo,hu⟩ := matched_low (w := w) (u := u) (U := U) (K := k) (S := S) (p := p) (g := g)
    (c := c) (M := M) (L := L) hk hpos h₁ h₂ hd ht hm
  refine r' A haA N hn hA' (weighted U w u) b J l hb hJ hl' hlo ?_ ?_
  · rw [weighted_rhs w u hP hχ hD]
    exact ho.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  · exact hu.trans (add_le_add (mul_le_mul_of_nonneg_right
      (show R ≤ J from le_max_right ..) (by positivity)) le_rfl)

end
end OnePatch.Angular.Calculus.Realization
