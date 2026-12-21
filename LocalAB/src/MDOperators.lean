import MPHLinear
import MWSingle

/-! Operator identities on physical representatives. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*} (w : Setting Ψ)

def QuadraticAt (v : Test E) (y : ℝ × E) (q : E) : Prop :=
  ∃ (c : ℂ) (l : E →L[ℝ] ℂ) (B : E →L[ℝ] E →L[ℝ] ℂ),
    ∀ᶠ z in 𝓝 q, physical v y z = c + l z + B z z

theorem physical_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Test E) (y : ℝ × E) (z : E) :
    physical (∑ i ∈ s, f i) y z = ∑ i ∈ s, physical (f i) y z := by
  change physicalLinear E (∑ i ∈ s, f i) y z = _
  rw [map_sum, Finset.sum_apply, Finset.sum_apply]
  rfl

theorem physical_qLap (v : Test E) (y : ℝ × E) (z : E) :
    physical (action w (qLap E Ψ) v) y z =
      -(∑ i : Index E, physical (action w (dirs etaProj i)
        (action w (dirs etaProj i) v)) y z) := by
  let A : Family E Ψ →+ Test E := {
    toFun := fun R => action w R v
    map_zero' := by rw [map_zero]; rfl
    map_add' := fun R T => by rw [map_add]; rfl }
  change physicalLinear E (A (-Denominator.lap Finset.univ (dirs etaProj))) y z = _
  rw [map_neg, map_neg, Pi.neg_apply, Pi.neg_apply, Denominator.lap, map_sum]
  change -physical (∑ i : Index E, A (dirs etaProj i * dirs etaProj i)) y z = _
  rw [physical_finset_sum]
  rfl

theorem physical_exp_pow (v : Test E) (y : ℝ × E) (z : E) (j : ℕ) :
    physical (action w ((expOp E Ψ)^j) v) y z =
      ((timeFactor y.1 ^ j : ℝ) : ℂ) * physical v y z := by
  let c : ℂ := ((timeFactor y.1 ^ j : ℝ) : ℂ)
  have hb : basePhysical (action w ((expOp E Ψ)^j) v) y =
      fun η => c * basePhysical v y η := by
    funext η
    unfold basePhysical
    have hv : (fun ξ => rep (action w ((expOp E Ψ)^j) v) (y.1,ξ,η)) =
        fun ξ => c * rep v (y.1,ξ,η) := by
      funext ξ
      rw [(exp_acts.pow j) w v (y.1,ξ,η), Complex.real_smul]
    rw [hv, synthesis_const]
    exact mul_left_comm _ _ _
  rw [physical, hb, synthesis_const, physical]
  exact mul_left_comm _ _ _

end
end OnePatch.Angular.Calculus.Realization
