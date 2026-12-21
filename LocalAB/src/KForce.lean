import KPatch
import KPolynomial
import KDecay

/-! The polynomial degree determines only the finite list of input norms.
The exponential rate holds for every fixed degree. -/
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

theorem DegreePatch.forcing_le {m : ℕ} (h : DegreePatch m W w P χ D u f g S c M L G K)
    (hk : 0 ≤ K) (hu : Separator U w) (hj : Separator J w) :
    ‖action w (forcing U P χ D) u‖ ≤ degreeCost m w u f g K * (1/3)^w.N := by
  have hm := W.main w
  have he := W.ends w
  have hp : m < 2 * (m/2+1) := by omega
  have h₁ := (FixedOrder.of_vanishing hu f (m/2+1) hm (fun y => (h.slope y).nonpos)
    (fun y q hn => qLap_pow_of_polynomial w f y q hp (h.polynomial y q hn))).1
  have h₂ := (hm.exterior h.chi h.range h.one _).trans (filter_tail w g)
  have hl := (FixedOrder.of_vanishing hj u (m/2+1) he h.endSign
    (fun y q hn => qLap_pow_of_polynomial w u y q hp (h.regular y q hn))).2
  have h₃ : ‖action w (U.val : Family E Ψ) (action w D (action w (filterOp E Ψ) u))‖ ≤
      K * (FixedOrder.cost w (m/2+1) u * price 17) * (1/3)^w.N := by
    refine (hm.transition he hk h.comm h.cost h.active _).trans ?_
    rw [mul_comm (w.N:ℝ) K,mul_assoc,mul_assoc K]
    exact mul_le_mul_of_nonneg_left hl hk
  unfold forcing degreeCost
  exact force_triangle (action w) (U.val : Family E Ψ) (filterOp E Ψ)
    (transport E Ψ+P) P (χ-1) u f g h.source h.pert (G := D) h₁ h₂ h₃

end
end OnePatch.Angular.Calculus.Realization
