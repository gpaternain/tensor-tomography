import MRPatch
import MDPolynomial
import MRDecay

/-! The two local polynomial hypotheses suffice to bound the full forcing.
The constants involve fixed inputs and fixed derivative orders only. -/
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

variable {J : (Family E Ψ)ˣ} {W : PatchWeights E U J} {w : Setting Ψ}
    {u f g : Test E} {S : Set E} {c M L G K : ℝ}

def polynomialCost (w : Setting Ψ) (u f g : Test E) (K : ℝ) :=
  ratioCost w f * price 16 + upper w.A g * price 16 + K * (ratioCost w u * price 17)

theorem polynomialCost_eq (w w' : Setting Ψ) (ha : w.A = w'.A) :
    polynomialCost w u f g K = polynomialCost w' u f g K := by
  rw [polynomialCost,polynomialCost,ha,ratioCost_eq w w' ha f,ratioCost_eq w w' ha u]

theorem PolynomialPatch.forcing_le (h : PolynomialPatch W w P χ D u f g S c M L G K)
    (hk : 0 ≤ K) (hu : Separator U w) (hj : Separator J w) :
    ‖action w (forcing U P χ D) u‖ ≤ polynomialCost w u f g K * (1/3)^w.N := by
  have hm := W.main w
  have he := W.ends w
  have h₁ := (hu.fixed_input f (hm.contract (fun y => (h.slope y).nonpos))
    (hm.off _ (fun y q hn => polynomial_residue w f y q (h.quadratic y q hn)))).1
  have h₂ := (hm.exterior h.chi h.range h.one _).trans (filter_tail w g)
  have hl := (hj.fixed_input u (he.contract h.endSign)
    (he.off _ (fun y q hn => polynomial_residue w u y q (h.regular y q hn)))).2
  have h₃ : ‖action w (U.val : Family E Ψ) (action w D (action w (filterOp E Ψ) u))‖ ≤
      K * (ratioCost w u * price 17) * (1/3)^w.N := by
    refine (hm.transition he hk h.comm h.cost h.active _).trans ?_
    rw [mul_comm (w.N:ℝ) K,mul_assoc,mul_assoc K]
    exact mul_le_mul_of_nonneg_left hl hk
  unfold forcing polynomialCost
  exact force_triangle (action w) (U.val : Family E Ψ) (filterOp E Ψ)
    (transport E Ψ+P) P (χ-1) u f g h.source h.pert (G := D) h₁ h₂ h₃

end
end OnePatch.Angular.Calculus.Realization
