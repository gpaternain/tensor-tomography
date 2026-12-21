import PMShape
import PMSpray
import PMInputAction

/-! A finite classical slope polynomial with smooth base coefficients. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6200
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] {Ψ : ℝ → Type*}
variable {P Q : Family E Ψ} {U : (Family E Ψ)ˣ} {w : Setting Ψ}

structure LocalSpray (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ι : Type*) where
  terms : Finset ι
  shape : ι → SprayShape E
  tail : ι → TailShape E
  a : ι → ℝ → ℝ × E → ℝ
  cut : ℝ × E → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (uncurry (a i))
  compact : ∀ i, HasCompactSupport (uncurry (a i))
  collar : ∀ i ε, ∃ r : ℝ, r < 1/4 ∧ ∀ y : ℝ × E, r < |y.1| → a i ε y = 0
  smoothCut : ContDiff ℝ ∞ cut
  compactCut : HasCompactSupport cut
  collarCut : ∃ r : ℝ, r < 1/4 ∧ ∀ t : ℝ, r < |t| → ∀ q, cut (t,q) = 0

variable {ι : Type*}
namespace LocalSpray
variable (R : LocalSpray E ι)

def χ (y : ℝ × E) (q : E) : ℝ := R.cut (y.1,q)

def g (ε : ℝ) (y : ℝ × E) (q : E) : E :=
  ∑ i ∈ R.terms, (ε * R.a i ε y * (R.shape i).symbol q) • (R.tail i).u

def lower (ε : ℝ) (y : ℝ × E) (q : E) : ℝ :=
  ∑ i ∈ R.terms, (ε * R.a i ε y * (R.shape i).symbol q) * (R.tail i).r

omit [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
omit [FiniteDimensional ℝ E] in
theorem cont_cut : Continuous (uncurry R.χ) :=
  R.smoothCut.continuous.comp (continuous_fst.fst.prodMk continuous_snd)

omit [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem cont_drift (ε : ℝ) : Continuous (uncurry (R.g ε)) := by
  unfold uncurry g
  refine continuous_finset_sum _ fun i _ => ?_
  exact ((continuous_const.mul ((R.smooth i).continuous.comp
    (continuous_const.prodMk continuous_fst))).mul
      ((R.shape i).smooth.continuous.comp continuous_snd)).smul continuous_const

theorem realization {p : ∀ ε, Ψ ε → ℝ × E → E → ℝ}
    (hp : ∀ ε ψ, CompactPhase (p ε ψ))
    (hu : ∀ w : Setting Ψ, Multiplies w U (p w.radius w.weight)) :
    ∃ X P F : Family E Ψ, (∀ w, ScalarAction w X R.χ) ∧
      (∀ w, DriftAction w P (R.g w.radius) (R.lower w.radius)) ∧
      SprayEstimate (physicalCoefficients E Ψ) (conjugate U) X P F := by
  obtain ⟨X,hX⟩ := exists_cut_action (Ψ := Ψ) R.cut R.smoothCut R.compactCut R.collarCut
  choose A hA using fun i => exists_base_action (Ψ := Ψ) (R.a i)
    (R.smooth i) (R.compact i) (R.collar i)
  refine ⟨X, ∑ i ∈ R.terms, A i * (R.shape i).m Ψ * (R.tail i).d Ψ,
    ∑ i ∈ R.terms, A i * (R.shape i).f Ψ * (R.tail i).d Ψ, hX, ?_, ?_⟩
  · intro w
    exact DriftAction.of_shapes R.terms R.shape R.tail (A := A)
      (a := fun i y _ => w.radius * R.a i w.radius y) (fun i _ => hA i w)
  · exact SprayEstimate.sum R.terms fun i _ =>
      physical_monomial (a := R.a i) (χ := R.cut) ((R.shape i).hm Ψ)
        ((R.tail i).hd Ψ) hX (hA i) R.smoothCut R.compactCut (R.smooth i) (R.compact i) hu hp

end LocalSpray

end
end OnePatch.Angular.Calculus.Realization
