import RInverseExact

/-! A finite binomial theorem in the common slab, with the actual q-Laplacian. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 180000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*} (w : Setting Ψ)

variable (E Ψ) in
def qLap : Family E Ψ := -Denominator.lap Finset.univ (dirs etaProj)

theorem qLap_acts : Acts (qLap E Ψ) (fun _ z => ‖z.2.2‖^2) :=
  (lap_acts etaProj).neg.congr (fun _ _ => neg_neg _)

def binomialPiece (u : Test E) (n j : ℕ) :=
  ((s w ^ 2)^(n-j) * (n.choose j : ℝ)) •
    action w ((expOp E Ψ)^j) (action w ((qLap E Ψ)^j) u)

theorem rep_binomial (u : Test E) (n j : ℕ) (z : Phase E) :
    rep (binomialPiece w u n j) z =
      ((timeFactor z.1 * ‖z.2.2‖^2)^j * (s w ^ 2)^(n-j) * n.choose j) • rep u z := by
  rw [binomialPiece,map_smul,SchwartzMap.smul_apply,(exp_acts.pow j) w _ z,
      (qLap_acts.pow j) w u z,smul_smul,smul_smul]
  congr 1
  rw [mul_pow]
  ring

theorem B_binomial (u : Test E) (n : ℕ) :
    action w ((baseB E Ψ)^n) u =
      ∑ j ∈ Finset.range (n+1), binomialPiece w u n j := by
  apply test_ext
  intro z
  rw [(B_acts.pow n) w u z,rep_finsum]
  simp_rw [rep_binomial]
  rw [← Finset.sum_smul,← add_pow,bb,add_comm]

/-- The derivative premise concerns the near term after inserting the slope cutoff.
The prefactor K and constant C are independent of the derivative order. -/
structure LaplacianBounds (u : Test E) (K C : ℝ) : Prop where
  pref : 0 ≤ K
  cost : 0 ≤ C
  powers : ∀ j, j ≤ w.N+8 → ‖action w ((qLap E Ψ)^j) u‖ ≤ K*(C*(w.N:ℝ)^2)^j

end
end OnePatch.Angular.Calculus.Realization
