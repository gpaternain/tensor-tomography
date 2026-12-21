import PMPolySymbol
import RShift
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


variable {C : Coefficients E Ψ} {φ : Family E Ψ →+* Family E Ψ}

abbrev sprayAxis (i : Index E) := stdOrthonormalBasis ℝ E i

theorem Shift.slope_word (h : Shift C φ) (i : Index E) :
    Word C.letters orderOne (φ (dirs etaProj i)) := by
  have e := C.differential.shift (Derivative.slope i) (h.slope i)
  rw [add_sub_cancel] at e
  exact e.final

theorem Shift.sprayD_word (h : Shift C φ) (i : Index E) :
    Word C.letters orderOne (φ (sprayD (sprayAxis i))) := by
  change Word C.letters orderOne (φ ((expOp E Ψ + expOp E Ψ) * dirs etaProj i))
  rw [map_mul,map_add,h.fixExp]
  have e := C.differential.coeffWord C.factor
  exact (e.add e).mul (h.slope_word i)

theorem Shift.sprayDD_word (h : Shift C φ) (i j : Index E) :
    Word C.letters 0 (φ (sprayDD (sprayAxis i) (sprayAxis j))) := by
  rw [sprayDD,map_neg,map_mul,h.fixExp,h.fixConstant]
  have e : Word C.letters 0 (expOp E Ψ) := C.differential.coeffWord C.factor
  have c : Word C.letters 0 (constantFamily
      (fun _ => 2 * ⟪sprayAxis i,sprayAxis j⟫)) := by
    rw [sprayAxis,sprayAxis,orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ E).orthonormal]
    split
    · have q : (constantFamily (fun _ => 2 * (1:ℝ)) : Family E Ψ) = 1+1 :=
        (constant_acts _).ext ((Acts.one.add Acts.one).congr (by intro w z; norm_num))
      rw [q]
      exact .add .one .one
    · have q : (constantFamily (fun _ => 2 * (0:ℝ)) : Family E Ψ) = 0 :=
        (constant_acts _).ext (by intro w v z; simp)
      rw [q]
      exact .zero _
  exact (e.mul c).neg

end
end OnePatch.Angular.Calculus.Realization
