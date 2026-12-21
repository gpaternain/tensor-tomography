import KRatio
import KPolyDef
import MRForce

/-! Polynomial hypotheses for the two weights, with one common upper
bound for the degrees of the source and of the polynomial end germs. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Real OnePatch.Packets
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6500
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
variable {Ψ : ℝ → Type*} {C : Coefficients E Ψ}
    {U : (Family E Ψ)ˣ} {P F χ D : Family E Ψ}

variable {J : (Family E Ψ)ˣ}

/-- The two weights can have different supports. -/
structure DegreePatch (m : ℕ) (W : PatchWeights E U J) (w : Setting Ψ) (P χ D : Family E Ψ)
    (u f g : Test E) (S : Set E) (c M L G K : ℝ) where
  source : action w (transport E Ψ + P) u = f
  pert : action w P u = g
  slope : ∀ y, SlopeCutoff (W.p w y) (W.g w y) c M L
  support : ∀ y q, q ∉ S → W.p w y q = -10 ∧ W.g w y q = 0
  bound : ∀ y q, ‖W.g w y q‖ ≤ G
  endBound : ∀ y q, ‖W.k w y q‖ ≤ G
  endSign : ∀ y q, W.j w y q ≤ 0
  polynomial : ∀ y q, W.p w y q ≠ -10 → PolynomialSlope m (physical f) y q
  regular : ∀ y q, W.j w y q ≠ -10 → PolynomialSlope m (physical u) y q
  cut : ℝ × E → E → ℝ
  rate : ℝ × E → E → ℝ
  chi : ScalarAction w χ cut
  comm : ScalarAction w D rate
  range : ∀ y q, cut y q ∈ Set.Icc (0:ℝ) 1
  one : ∀ y q, W.p w y q ≠ -10 → cut y q = 1
  cost : ∀ y q, |rate y q| ≤ w.N*K
  active : ∀ y q, rate y q ≠ 0 → W.p w y q ≤ W.j w y q

variable {J : (Family E Ψ)ˣ} {W : PatchWeights E U J} {w : Setting Ψ}
    {u f g : Test E} {S : Set E} {c M L G K : ℝ}

def degreeCost (m : ℕ) (w : Setting Ψ) (u f g : Test E) (K : ℝ) :=
  FixedOrder.cost w (m/2+1) f * price 16 + upper w.A g * price 16 + K * (FixedOrder.cost w (m/2+1) u * price 17)

theorem degreeCost_eq (m : ℕ) (w w' : Setting Ψ) (ha : w.A = w'.A) :
    degreeCost m w u f g K = degreeCost m w' u f g K := by
  rw [degreeCost,degreeCost,ha,FixedOrder.cost_eq w w' ha (m/2+1) f,FixedOrder.cost_eq w w' ha (m/2+1) u]

end
end OnePatch.Angular.Calculus.Realization
