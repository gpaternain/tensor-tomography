import RConjugate
import RGaussTest
import RGaussBump
import RTotal

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

open OnePatch.Packets
set_option maxRecDepth 5500
set_option maxHeartbeats 5000000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
variable {Ψ : ℝ → Type*} {C : Coefficients E Ψ}
    {U : (Family E Ψ)ˣ} {P F χ D : Family E Ψ}

def weighted (U : (Family E Ψ)ˣ) (w : Setting Ψ) (u : Test E) :=
  action w ((U.val : Family E Ψ) * filterOp E Ψ) u

def MatchesWeight (U : (Family E Ψ)ˣ) (w : Setting Ψ) (u : Test E)
    (p : ℝ × E → E → ℝ) : Prop :=
  ∃ f : ℝ × E → E → ℂ, PhysicalMatch f (action w (filterOp E Ψ) u) ∧
    PhysicalMatch (fun y => attenuate (p y) w.N (f y)) (weighted U w u)

theorem matched_low {w : Setting Ψ} {u : Test E}
    {c M L : ℝ} {S : Set E} [IsFiniteMeasure (volume.restrict S)]
    {K : E → ℂ} (hk : CutKernel K) (hc : 0 < c)
    (ha : 15*c ≤ w.A^2) (ha' : 9 * loss K c M L 1 ≤ w.A^2)
    {p : ℝ × E → E → ℝ} {g : ℝ × E → E → E}
    (hd : ∀ y, SlopeCutoff (p y) (g y) c M L)
    (he : ∀ y z, z ∉ S → p y z = -10 ∧ g y z = 0)
    (hm : MatchesWeight U w u p) :
    ∃ b l : ℝ, 0 ≤ b ∧ (8+(w.N:ℝ))*l^2 ≤ 1 ∧ lowEnergy w (weighted U w u) ≤ b^2 ∧
      b ≤ rateConst S c M (fixedCost w.A u) 32 * (1/3)^w.N + l*‖weighted U w u‖ := by
  obtain ⟨f,hu,hv⟩ := hm
  obtain ⟨hB,hlow,hall⟩ := fixed_cost w u
  exact lowEnergy_gaussian w (u := action w (filterOp E Ψ) u) (v := weighted U w u)
    (f := f) (g := g) (p := p) (C := c) (M := M) (L := L) (S := S) (K := K)
    (B := fixedCost w.A u) hk hc ha ha' hd he hu hv hB 32 hlow hall

theorem weighted_rhs (w : Setting Ψ) (u : Test E)
    (hP : filterOp E Ψ * P * recoverOp E Ψ = P+F)
    (hc : χ * ↑U = ↑U * χ) (hd : bracket (transport E Ψ+χ*P) ↑U = ↑U * D) :
    action w (transport E Ψ + χ*P + conjugate U (symOp E Ψ) + χ*conjugate U F)
      (weighted U w u) = action w (forcing U P χ D) u := by
  exact congrArg (fun X : Family E Ψ => action w X u) (rhs U P F χ D hP hc hd)

end
end OnePatch.Angular.Calculus.Realization
