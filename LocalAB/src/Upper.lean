import Normalized
namespace OnePatch.Physical
open Concrete MeasureTheory Transverse Perturbation Model
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {Ω : Set X} {s : Form X ι} {w : Test μ Ω} {h δ B : ℝ}

variable [Fintype ι]

/-- The four conclusions of the localization estimate used on a cell. -/
structure Upper (s : Form X ι) (β : ι → X) (u : Test μ Ω) (φ : Coef X)
    (h A δ B R Rcr : ℝ) : Prop where
  norm : CoreNorm.N δ h s.Y s.Z u = 1
  jets : SampleSet s u h δ B
  spray : ‖physical s μ Ω h A φ u‖ ≤ R*h
  cr : crError s β h A φ 0 u ≤ Rcr * (h/A)

end
end OnePatch.Physical
