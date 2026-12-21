import PMGerm
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6200
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] {Ψ : ℝ → Type*}
variable {P Q : Family E Ψ} {U : (Family E Ψ)ˣ} {w : Setting Ψ}
open OnePatch.Midpoint Metric
variable {n : ℕ}

variable {b : OrthonormalBasis (Fin n) ℝ E} {χ : ℝ × E → E → ℝ}
    {g : ℝ × E → E → E} {a : ℝ × E → E → ℝ} {T : TubePhases E}
    {u : (ℝ × E) × E → ℂ} {r : ℝ}

theorem OnTube.source (h : OnTube b χ g a T u r)
    {v : Test E} (hv : physical v = curry u) (hP : DriftAction w P g a)
    (y : ℝ × E) (q : E) (hq : T.p y q ≠ -10) :
    QuadraticAt (action w (Realization.transport E Ψ + P) v) y q := by
  obtain ⟨C,l,d,heq⟩ := h.quadratic y q hq
  refine ⟨C,l,d,?_⟩
  have ht : ∀ᶠ z in 𝓝 q, T.p y z ≠ -10 :=
    ((q_smooth (a := uncurry T.p) T.main.unpacked.1 y).continuous.continuousAt).eventually_ne hq
  filter_upwards [heq,ht] with z hz hz'
  change physical (action w (Realization.transport E Ψ) v + action w P v) y z = _
  rw [physical_add,Pi.add_apply,Pi.add_apply,spacetime_transport,hP,hv]
  rw [driftSource,h.one y z hz',Complex.ofReal_one,one_mul] at hz
  exact hz

theorem OnTube.test_regular (h : OnTube b χ g a T u r) {v : Test E}
    (hv : physical v = curry u) (y : ℝ × E) (q : E) (hq : T.j y q ≠ -10) :
    QuadraticAt v y q := by
  unfold QuadraticAt
  rw [hv]
  exact h.regular y q hq

theorem DriftAction.fixed {w₀ : Setting Ψ} (hw : DriftAction w P g a)
    (h₀ : DriftAction w₀ P g a) (v : Test E) :
    action w (Realization.transport E Ψ + P) v = action w₀ (Realization.transport E Ψ + P) v ∧
    action w P v = action w₀ P v := by
  have pert : action w P v = action w₀ P v := by
    apply physical_injective
    funext y q
    exact (hw v y q).trans (h₀ v y q).symm
  refine ⟨?_,pert⟩
  change action w (Realization.transport E Ψ) v + action w P v = _
  rw [pert]
  rfl

end
end OnePatch.Angular.Calculus.Realization
