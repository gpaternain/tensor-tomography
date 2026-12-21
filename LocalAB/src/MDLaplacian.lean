import MDPhysical
import MDOperators
import MDLocal

/-! A quadratic germ in the slope variable has locally constant
Laplacian. The squared Laplacian therefore vanishes on the same germ. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*} (w : Setting Ψ)

private theorem md (v : Test E) (y : ℝ × E) (i : Index E) :
    MinusDirection (stdOrthonormalBasis ℝ E i) (physical v y)
      (physical (action w (dirs etaProj i) v) y) :=
  physical_direction w i v y

theorem quadratic_qLap_const (v : Test E) (y : ℝ × E) (q : E)
    (h : QuadraticAt v y q) :
    ∃ a : ℂ, ∀ᶠ z in 𝓝 q, physical (action w (qLap E Ψ) v) y z = a := by
  obtain ⟨c,l,B,he⟩ := h
  let e := stdOrthonormalBasis ℝ E
  refine ⟨-(∑ i : Index E, (B (e i) (e i) + B (e i) (e i))), ?_⟩
  have hd : ∀ᶠ z in 𝓝 q, ∀ i : Index E, physical (action w (dirs etaProj i)
      (action w (dirs etaProj i) v)) y z = B (e i) (e i) + B (e i) (e i) :=
    eventually_all.mpr fun i => (md w v y i).quadratic (md w _ y i) he
  filter_upwards [hd] with z hz
  rw [physical_qLap]
  exact congrArg Neg.neg (Finset.sum_congr rfl (fun i _ => hz i))

theorem qLap_of_local_const (v : Test E) (y : ℝ × E) (q : E)
    {a : ℂ} (h : ∀ᶠ z in 𝓝 q, physical v y z = a) :
    ∀ᶠ z in 𝓝 q, physical (action w (qLap E Ψ) v) y z = 0 := by
  have hd : ∀ᶠ z in 𝓝 q, ∀ i : Index E, physical (action w (dirs etaProj i)
      (action w (dirs etaProj i) v)) y z = 0 :=
    eventually_all.mpr fun i => (md w _ y i).local_const ((md w v y i).local_const h)
  filter_upwards [hd] with z hz
  rw [physical_qLap, Finset.sum_eq_zero (fun i _ => hz i), neg_zero]

theorem qLap_sq_of_quadratic (v : Test E) (y : ℝ × E) (q : E)
    (h : QuadraticAt v y q) :
    ∀ᶠ z in 𝓝 q, physical (action w ((qLap E Ψ)^2) v) y z = 0 := by
  obtain ⟨a,ha⟩ := quadratic_qLap_const w v y q h
  rw [sq]
  exact qLap_of_local_const w _ y q ha

theorem qLap_pow_of_local_zero (v : Test E) (y : ℝ × E) (q : E)
    (h : ∀ᶠ z in 𝓝 q, physical v y z = 0) (j : ℕ) :
    ∀ᶠ z in 𝓝 q, physical (action w ((qLap E Ψ)^j) v) y z = 0 := by
  induction j with
  | zero => rw [pow_zero, map_one, AddMonoid.End.one_apply]; exact h
  | succ j ih =>
    rw [pow_succ']
    exact qLap_of_local_const w _ y q ih

end
end OnePatch.Angular.Calculus.Realization
