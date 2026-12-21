import PMDrift
import PMPoly

/-! Realizations of the finite monomial spray and its constant and
directional tails. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6400

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*} {w : Setting Ψ} {P Q χ : Family E Ψ}
    {g : ℝ × E → E → E} {a b c : ℝ × E → E → ℝ}

theorem SprayTail.drift (hd : SprayTail P) :
    ∃ (u : E) (b : ℝ), ∀ w, DriftAction w P (fun _ _ => u) (fun _ _ => b) := by
  cases hd with
  | slope i => exact ⟨-sprayAxis i,0,fun _ => DriftAction.slope i⟩
  | unit => exact ⟨0,1,fun _ => DriftAction.unit⟩

theorem ScalarAction.times (ha : ScalarAction w P a) (hb : ScalarAction w Q b) :
    ScalarAction w (P * Q) (fun y q => a y q * b y q) := by
  intro v y q
  change physical (action w P (action w Q v)) y q = _
  rw [ha,hb,Complex.ofReal_mul,mul_assoc]

theorem SprayMonomial.scalar (hm : SprayMonomial P Q) :
    ∃ m : E → ℝ, ∀ w, ScalarAction w P (fun _ q => m q) := by
  have h (w : Setting Ψ) (i : Index E) :
      ScalarAction w (sprayX i) (fun _ q => ⟪sprayAxis i,q⟫) :=
    physical_coordinate w (sprayAxis i)
  cases hm with
  | constant =>
    refine ⟨fun _ => 1,?_⟩
    intro w v y q
    rw [Complex.ofReal_one,one_mul]
    rfl
  | linear i => exact ⟨fun q => ⟪sprayAxis i,q⟫,fun w => h w i⟩
  | quadratic i j => exact ⟨fun q => ⟪sprayAxis i,q⟫ * ⟪sprayAxis j,q⟫,
      fun w => (h w i).times (h w j)⟩
  | cubic i j k => exact ⟨fun q => ⟪sprayAxis i,q⟫ * ⟪sprayAxis j,q⟫ * ⟪sprayAxis k,q⟫,
      fun w => ((h w i).times (h w j)).times (h w k)⟩

theorem DriftAction.spray {ι : Type*} (s : Finset ι)
    {A M D : ι → Family E Ψ} {a m : ι → ℝ × E → E → ℝ}
    {u : ι → E} {r : ι → ℝ}
    (ha : ∀ i ∈ s, ScalarAction w (A i) (a i))
    (hm : ∀ i ∈ s, ScalarAction w (M i) (m i))
    (hd : ∀ i ∈ s, DriftAction w (D i) (fun _ _ => u i) (fun _ _ => r i)) :
    DriftAction w (∑ i ∈ s, A i * M i * D i)
      (fun y q => ∑ i ∈ s, (a i y q * m i y q) • u i)
      (fun y q => ∑ i ∈ s, (a i y q * m i y q) * r i) :=
  DriftAction.sum s (fun i hi => (hd i hi).scalar ((ha i hi).times (hm i hi)))

end
end OnePatch.Angular.Calculus.Realization
