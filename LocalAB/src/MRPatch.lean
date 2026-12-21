import MRSupport

/-! Local geometric conditions for the forcing. On the support of each
weight above the background value, the corresponding input is quadratic
as a germ in the slope. The endpoint hypothesis allows affine data. -/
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

/-- A physical transport weight and a weight on the end patches. -/
structure PatchWeights (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
    {Ψ : ℝ → Type*} (U J : (Family E Ψ)ˣ) where
  p : Setting Ψ → ℝ × E → E → ℝ
  j : Setting Ψ → ℝ × E → E → ℝ
  g : Setting Ψ → ℝ × E → E → E
  k : Setting Ψ → ℝ × E → E → E
  main : ∀ w, Multiplies w U (p w)
  ends : ∀ w, Multiplies w J (j w)
  dp : ∀ w y q, HasFDerivAt (p w y) (innerSL ℝ (g w y q)) q
  dj : ∀ w y q, HasFDerivAt (j w y) (innerSL ℝ (k w y q)) q

variable {J : (Family E Ψ)ˣ}

/-- Each inclusion is pointwise in physical coordinates. -/
structure PolynomialPatch (W : PatchWeights E U J) (w : Setting Ψ) (P χ D : Family E Ψ)
    (u f g : Test E) (S : Set E) (c M L G K : ℝ) where
  source : action w (transport E Ψ + P) u = f
  pert : action w P u = g
  slope : ∀ y, SlopeCutoff (W.p w y) (W.g w y) c M L
  support : ∀ y q, q ∉ S → W.p w y q = -10 ∧ W.g w y q = 0
  bound : ∀ y q, ‖W.g w y q‖ ≤ G
  endBound : ∀ y q, ‖W.k w y q‖ ≤ G
  endSign : ∀ y q, W.j w y q ≤ 0
  quadratic : ∀ y q, W.p w y q ≠ -10 → QuadraticAt f y q
  regular : ∀ y q, W.j w y q ≠ -10 → QuadraticAt u y q
  cut : ℝ × E → E → ℝ
  rate : ℝ × E → E → ℝ
  chi : ScalarAction w χ cut
  comm : ScalarAction w D rate
  range : ∀ y q, cut y q ∈ Set.Icc (0:ℝ) 1
  one : ∀ y q, W.p w y q ≠ -10 → cut y q = 1
  cost : ∀ y q, |rate y q| ≤ w.N*K
  active : ∀ y q, rate y q ≠ 0 → W.p w y q ≤ W.j w y q

end
end OnePatch.Angular.Calculus.Realization
