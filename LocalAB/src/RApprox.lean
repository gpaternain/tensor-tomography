import RCompare
import RInverseComplete
open Real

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

theorem split_rate {r τ : ℝ} (hr : 2*τ+r ≤ log 2) (N : ℕ) :
    exp (r*N) * (1/2)^N ≤ exp (-2*τ*N) := by
  have hh : (1/2:ℝ)^N = exp (-(N:ℝ) * log 2) := by
    rw [neg_mul,exp_neg,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2),one_div,inv_pow]
  rw [hh,← exp_add]
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) N)]

/-- The threshold is independent of N. Only one unfiltered u is used
as N varies. The already proved low-frequency bound is internal. -/
theorem patch_approximation (h : Shift C (conjugate U))
    (hp : Cutoff C.letters (χ*P))
    (hc : Correction C.letters (shifted (conjugate U)) (χ*conjugate U F))
    (hP : filterOp E Ψ * P * recoverOp E Ψ = P+F)
    (hχ : χ * ↑U = ↑U * χ) (hD : bracket (transport E Ψ+χ*P) ↑U = ↑U * D)
    {r τ : ℝ} (ht : 0 < τ) (hr : 2*τ+r ≤ log 2) :
    ∃ d : ℝ, 0 < d ∧ d < 1/2 ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε, ∀ he : 0 < ε, ε < ρ → ∀ ψ : Ψ ε,
      ∀ c M L : ℝ, 0 < c → ∃ A₀ : ℝ, 9 ≤ A₀ ∧ ∀ A, A₀ ≤ A →
      ∀ (u : Test E) (S : Set E) [IsFiniteMeasure (volume.restrict S)] (K : ℝ),
      ∃ H : ℝ, 0 ≤ H ∧ ∀ N, ∀ hn : 1 ≤ N, ∀ hA : 9 ≤ A,
      let w : Setting Ψ := ⟨ε,ψ,A,N,he,hA,hn⟩
      ∀ (p : ℝ × E → E → ℝ) (g : ℝ × E → E → E),
      (∀ y, SlopeCutoff (p y) (g y) c M L) →
      (∀ y z, z ∉ S → p y z = -10 ∧ g y z = 0) →
      ‖action w (forcing U P χ D) u‖ ≤ K * (1/3)^N →
      ∀ (v : Test E) (R : Family E Ψ) (J : (Family E Ψ)ˣ) (a : ℝ),
      SplitProfile U w u v p r → 3*τ ≤ a*A → Separator J w →
      (∀ f, ‖action w R f‖ ≤ ‖f‖) →
      (∀ f, exp (a*s w)*‖action w R f‖ ≤ ‖action w (J.val : Family E Ψ) f‖) →
      action w (J.val : Family E Ψ) v = v →
      ‖action w R (u - inverseApprox w d u)‖ ≤
        2^8 * (H + totalBudget A τ u) * exp (-τ*N) ∧
      ∀ I : List (Index E), I.length ≤ 2 * ⌈d * (N:ℝ)⌉₊ →
        ‖angleWord w I (inverseApprox w d u)‖ ≤
          totalBudget A τ u * exp ((log 256 + τ)*N) * (A*N)^I.length := by
  obtain ⟨d,hd,hd',approximate⟩ := inverse_extraction_real (E := E) (Ψ := Ψ) ht
  obtain ⟨ρ,hρ,t⟩ := patch_decay h hp hc hP hχ hD
  refine ⟨d,hd,hd',ρ,hρ,?_⟩
  intro ε he hε ψ c M L hc'
  obtain ⟨A₀,h₀,j⟩ := t ε he hε ψ c M L hc'
  refine ⟨A₀,h₀,?_⟩
  intro A hA u S _ K
  obtain ⟨H,hH,l⟩ := j A hA u S K
  refine ⟨H,hH,?_⟩
  intro N hn hA' w p g hcut hout ho v R J a hsplit ha hj hR hJ hv
  have hnear := l N hn hA' p g hcut hout ⟨hsplit.f,hsplit.raw,hsplit.shifted⟩ ho
  have hh : 3*τ*w.N ≤ a*s w := by
    rw [s,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
  refine approximate w R J u v a H hh hj hR hJ hv hsplit.contract ?_
  refine hsplit.near_le.trans ((mul_le_mul_of_nonneg_left hnear (exp_pos _).le).trans ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (split_rate hr N) hH

end
end OnePatch.Angular.Calculus.Realization
