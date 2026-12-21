import MFTube
import PMShift
import PMDriftSource
import PMDriftShift
import PMInputTest
/-! A local transport problem stated entirely on ordinary functions. -/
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

/-- The two phases can be selected after fixing the radius. -/
structure TubePhases (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  p : ℝ × E → E → ℝ
  j : ℝ × E → E → ℝ
  main : CompactPhase p
  ends : CompactPhase j

def QuadraticSlope (v : ℝ × E → E → ℂ) (y : ℝ × E) (q : E) : Prop :=
  ∃ (c : ℂ) (l : E →L[ℝ] ℂ) (B : E →L[ℝ] E →L[ℝ] ℂ),
    ∀ᶠ z in 𝓝 q, v y z = c + l z + B z z

def HolomorphicSlope (b : OrthonormalBasis (Fin n) ℝ E)
    (u : (ℝ × E) × E → ℂ) (r : ℝ) : Prop :=
  ∃ (V : (Fin n → ℂ) → Lp ℂ 2 (volume : Measure (ℝ × E))) (δ : ℝ),
    0 < δ ∧ DifferentiableOn ℂ V (ball 0 δ) ∧
    ∀ᶠ x : Fin n → ℝ in 𝓝 0, (fun y => V (OnePatch.Physical.Geometry.Contour.realAngles x) y) =ᵐ[volume]
      (ball (0 : ℝ × E) r).indicator (fun y => u (y,slopeFrame b x))

/-- All tube conditions refer to the classical equation, and only require
quadraticity as a germ in the individual slope fibre. -/
structure OnTube (b : OrthonormalBasis (Fin n) ℝ E) (χ : ℝ × E → E → ℝ)
    (g : ℝ × E → E → E) (a : ℝ × E → E → ℝ)
    (T : TubePhases E) (u : (ℝ × E) × E → ℂ) (r : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  compact : HasCompactSupport u
  collar : ∃ s : ℝ, s < 1/4 ∧ ∀ y : ℝ × E, ∀ q, s < |y.1| → u (y,q) = 0
  pos : 0 < r
  plateau : ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r, T.p y (slopeFrame b x) = 0
  background : HasCompactSupport (fun z : (ℝ × E) × E => T.p z.1 z.2 + 10)
  sign : ∀ y q, T.p y q ≤ 0
  endSign : ∀ y q, T.j y q ≤ 0
  range : ∀ y q, χ y q ∈ Set.Icc (0:ℝ) 1
  one : ∀ y q, T.p y q ≠ -10 → χ y q = 1
  active : ∀ y q, driftPhase χ g T.p y q ≠ 0 → T.p y q ≤ T.j y q
  quadratic : ∀ y q, T.p y q ≠ -10 →
    QuadraticSlope (driftSource χ g a (curry u)) y q
  regular : ∀ y q, T.j y q ≠ -10 → QuadraticSlope (curry u) y q

theorem OnTube.realize {b : OrthonormalBasis (Fin n) ℝ E} {χ : ℝ × E → E → ℝ}
    {g : ℝ × E → E → E} {a : ℝ × E → E → ℝ} {T : TubePhases E}
    {u : (ℝ × E) × E → ℂ} {r : ℝ} (h : OnTube b χ g a T u r) :
    ∃ v : Test E, physical v = curry u ∧ (PhysicalGerm b v r → HolomorphicSlope b u r) := by
  obtain ⟨v,hv⟩ := physical_preimage u h.smooth h.compact h.collar
  have hv' : physical v = curry u := funext fun y => funext fun q => hv y q
  refine ⟨v,hv',?_⟩
  unfold PhysicalGerm
  rw [hv']
  exact id

end
end OnePatch.Angular.Calculus.Realization
