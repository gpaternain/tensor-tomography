import RQuotients
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function ProductRule SymbolAction
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6400
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*}


/-- The exact unshifted identity used by the tube estimate. -/
def SprayIdentity (P F : Family E Ψ) : Prop :=
  filterOp E Ψ * P * recoverOp E Ψ = P + F

namespace SprayIdentity
variable {P F Q G a d : Family E Ψ}

theorem commuting (h : filterOp E Ψ * P = P * filterOp E Ψ) : SprayIdentity P 0 := by
  rw [SprayIdentity,h,mul_assoc,filter_unit.1,mul_one,add_zero]

theorem linear (i : E) :
    SprayIdentity (coordinate i) (q₁ (filterOp E Ψ) (recoverOp E Ψ) (coordinate i)) :=
  ProductRule.first filter_unit.1 _

theorem quadratic (i j : E) :
    SprayIdentity (coordinate i * coordinate j)
      (e₂ (filterOp E Ψ) (recoverOp E Ψ) (coordinate i) (coordinate j)) :=
  ProductRule.second filter_unit.1 _ _

theorem cubic (i j k : E) :
    SprayIdentity (coordinate i * coordinate j * coordinate k)
      (e₃ (filterOp E Ψ) (recoverOp E Ψ) (coordinate i) (coordinate j) (coordinate k)) :=
  ProductRule.third filter_unit.1 _ _ _

theorem with_factors (h : SprayIdentity P F)
    (ha : filterOp E Ψ * a = a * filterOp E Ψ)
    (hd : filterOp E Ψ * d = d * filterOp E Ψ) :
    SprayIdentity (a * P * d) (a * F * d) := by
  have hr : d * recoverOp E Ψ = recoverOp E Ψ * d := by
    calc
      _ = recoverOp E Ψ * (filterOp E Ψ * d) * recoverOp E Ψ := by
        rw [← mul_assoc,filter_unit.2,one_mul]
      _ = _ := by
        rw [hd,← mul_assoc,mul_assoc (recoverOp E Ψ*d),filter_unit.1,mul_one]
  exact ProductRule.with_factors ha hr h

theorem add (h : SprayIdentity P F) (g : SprayIdentity Q G) :
    SprayIdentity (P+Q) (F+G) := by
  unfold SprayIdentity at *
  rw [mul_add,add_mul,h,g,add_add_add_comm]

theorem sum {ι : Type*} (s : Finset ι) {p f : ι → Family E Ψ}
    (h : ∀ i ∈ s, SprayIdentity (p i) (f i)) :
    SprayIdentity (∑ i ∈ s, p i) (∑ i ∈ s, f i) := by
  rw [SprayIdentity,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl h

theorem finite_spray {ι : Type*} (s : Finset ι) {p f l r : ι → Family E Ψ}
    (h : ∀ i ∈ s, SprayIdentity (p i) (f i))
    (hl : ∀ i ∈ s, filterOp E Ψ * l i = l i * filterOp E Ψ)
    (hr : ∀ i ∈ s, filterOp E Ψ * r i = r i * filterOp E Ψ) :
    filterOp E Ψ * (∑ i ∈ s, l i * p i * r i) * recoverOp E Ψ =
      (∑ i ∈ s, l i * p i * r i) + ∑ i ∈ s, l i * f i * r i :=
  sum s (fun i hi => (h i hi).with_factors (hl i hi) (hr i hi))

end SprayIdentity

theorem filter_freqDir_commute (L : Phase E →L[ℝ] ℝ) :
    filterOp E Ψ * freqDir L = freqDir L * filterOp E Ψ := by
  apply action_ext
  intro w v
  apply test_ext
  intro z
  change rep (action w (filterOp E Ψ) (action w (freqDir L) v)) z =
    rep (action w (freqDir L) (action w (filterOp E Ψ) v)) z
  rw [filter_acts w _ z,freqDir_apply,freqDir_apply,filter_acts w v z,
    mul_smul_comm,smul_comm]

end
end OnePatch.Angular.Calculus.Realization
