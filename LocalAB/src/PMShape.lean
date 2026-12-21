import PMDriftSpray
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Real
open scoped RealInnerProductSpace ContDiff ENat
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6400

/-- A monomial in the slope coordinates. Indices may repeat. -/
inductive SprayShape (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  | scalar
  | linear (i : Index E)
  | quadratic (i j : Index E)
  | cubic (i j k : Index E)

/-- A zeroth order term or the negative derivative in a slope direction. -/
inductive TailShape (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  | unit
  | slope (i : Index E)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def SprayShape.symbol (s : SprayShape E) (q : E) : ℝ :=
  match s with
  | .scalar => 1
  | .linear i => ⟪sprayAxis i,q⟫
  | .quadratic i j => ⟪sprayAxis i,q⟫ * ⟪sprayAxis j,q⟫
  | .cubic i j k => ⟪sprayAxis i,q⟫ * ⟪sprayAxis j,q⟫ * ⟪sprayAxis k,q⟫

theorem SprayShape.smooth (s : SprayShape E) : ContDiff ℝ ∞ s.symbol := by
  have h (i : Index E) : ContDiff ℝ ∞ (fun q => ⟪sprayAxis i,q⟫) :=
    (innerSL ℝ (sprayAxis i)).contDiff
  cases s with
  | scalar => exact contDiff_const
  | linear i => exact h i
  | quadratic i j => exact (h i).mul (h j)
  | cubic i j k => exact ((h i).mul (h j)).mul (h k)

def TailShape.u (t : TailShape E) : E :=
  match t with
  | .unit => 0
  | .slope i => -sprayAxis i

def TailShape.r (t : TailShape E) : ℝ :=
  match t with
  | .unit => 1
  | .slope _ => 0

variable [MeasurableSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] {Ψ : ℝ → Type*}

namespace SprayShape

def m (s : SprayShape E) (Ψ : ℝ → Type*) : Family E Ψ :=
  match s with
  | .scalar => 1
  | .linear i => sprayX i
  | .quadratic i j => sprayX i * sprayX j
  | .cubic i j k => sprayX i * sprayX j * sprayX k

def f (s : SprayShape E) (Ψ : ℝ → Type*) : Family E Ψ :=
  match s with
  | .scalar => 0
  | .linear i => sprayQ₁ (sprayAxis i)
  | .quadratic i j => sprayE₂ (sprayAxis i) (sprayAxis j)
  | .cubic i j k => sprayE₃ (sprayAxis i) (sprayAxis j) (sprayAxis k)

theorem hm (s : SprayShape E) (Ψ : ℝ → Type*) : SprayMonomial (s.m Ψ) (s.f Ψ) := by
  cases s with
  | scalar => exact .constant
  | linear i => exact .linear i
  | quadratic i j => exact .quadratic i j
  | cubic i j k => exact .cubic i j k

theorem action (s : SprayShape E) (w : Setting Ψ) :
    ScalarAction w (s.m Ψ) (fun _ q => s.symbol q) := by
  have h (i : Index E) : ScalarAction w (sprayX i) (fun _ q => ⟪sprayAxis i,q⟫) :=
    physical_coordinate w (sprayAxis i)
  cases s with
  | scalar =>
    intro v y q
    change physical v y q = ((1 : ℝ) : ℂ) * physical v y q
    rw [Complex.ofReal_one,one_mul]
  | linear i => exact h i
  | quadratic i j => exact (h i).times (h j)
  | cubic i j k => exact ((h i).times (h j)).times (h k)

end SprayShape

namespace TailShape

def d (t : TailShape E) (Ψ : ℝ → Type*) : Family E Ψ :=
  match t with
  | .unit => 1
  | .slope i => dirs etaProj i

theorem hd (t : TailShape E) (Ψ : ℝ → Type*) : SprayTail (t.d Ψ) := by
  cases t with
  | unit => exact .unit
  | slope i => exact .slope i

theorem action (t : TailShape E) (w : Setting Ψ) :
    DriftAction w (t.d Ψ) (fun _ _ => t.u) (fun _ _ => t.r) := by
  cases t with
  | unit => exact .unit
  | slope i => exact .slope i

end TailShape

theorem DriftAction.of_shapes {ι : Type*} {w : Setting Ψ} (s : Finset ι)
    (M : ι → SprayShape E) (D : ι → TailShape E)
    {A : ι → Family E Ψ} {a : ι → ℝ × E → E → ℝ}
    (ha : ∀ i ∈ s, ScalarAction w (A i) (a i)) :
    DriftAction w (∑ i ∈ s, A i * (M i).m Ψ * (D i).d Ψ)
      (fun y q => ∑ i ∈ s, (a i y q * (M i).symbol q) • (D i).u)
      (fun y q => ∑ i ∈ s, (a i y q * (M i).symbol q) * (D i).r) :=
  DriftAction.spray s (M := fun i => (M i).m Ψ) (D := fun i => (D i).d Ψ)
    (m := fun i _ q => (M i).symbol q) (u := fun i => (D i).u) (r := fun i => (D i).r)
    ha (fun i _ => (M i).action w) (fun i _ => (D i).action w)

end
end OnePatch.Angular.Calculus.Realization
