import FSupport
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

/-- No exponential estimate on the forcing is assumed. -/
theorem tube_approximation (h : Shift C (conjugate U))
    (hp : Cutoff C.letters (χ*P))
    (hc : Correction C.letters (shifted (conjugate U)) (χ*conjugate U F))
    (hP : filterOp E Ψ * P * recoverOp E Ψ = P+F)
    (hχ : χ * ↑U = ↑U * χ) (hD : bracket (transport E Ψ+χ*P) ↑U = ↑U * D)
    {r τ : ℝ} (ht : 0 < τ) (hr : 2*τ+r ≤ log 2) :
    ∃ d : ℝ, 0 < d ∧ d < 1/2 ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε, ∀ he : 0 < ε, ε < ρ → ∀ ψ : Ψ ε,
      ∀ c M L : ℝ, 0 < c → ∃ A₀ : ℝ, 9 ≤ A₀ ∧ ∀ A, A₀ ≤ A →
      ∀ (u f g₀ : Test E) (S : Set E) [IsFiniteMeasure (volume.restrict S)] (K B c₀ L₀ : ℝ),
      ∃ H : ℝ, 0 ≤ H ∧ ∀ N, ∀ hn : 1 ≤ N, ∀ hA : 9 ≤ A,
      let w : Setting Ψ := ⟨ε,ψ,A,N,he,hA,hn⟩
      ∀ (p : ℝ × E → E → ℝ) (g : ℝ × E → E → E),
      (∀ y, SlopeCutoff (p y) (g y) c M L) →
      (∀ y z, z ∉ S → p y z = -10 ∧ g y z = 0) →
      TubeData w U P χ D u f g₀ K B c₀ L₀ →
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
  obtain ⟨d,hd,hd',ρ,hρ,t⟩ := patch_approximation h hp hc hP hχ hD ht hr
  refine ⟨d,hd,hd',ρ,hρ,?_⟩
  intro ε he hε ψ c M L hc'
  obtain ⟨A₀,h₀,j⟩ := t ε he hε ψ c M L hc'
  refine ⟨A₀,h₀,?_⟩
  intro A hA u f g₀ S _ K B c₀ L₀
  obtain ⟨H,hH,l⟩ := j A hA u S (forceCost A u f g₀ K B L₀)
  refine ⟨H,hH,?_⟩
  intro N hn hA' w p g hcut hout hf
  exact l N hn hA' p g hcut hout hf.forcing_le

end
end OnePatch.Angular.Calculus.Realization
