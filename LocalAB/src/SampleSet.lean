import CutoffTheorem

namespace OnePatch.Physical
open Concrete MeasureTheory Transverse Perturbation Model
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {Ω : Set X} {s : Form X ι} {w : Test μ Ω} {h δ B : ℝ}

structure SampleSet (s : Form X ι) (u : Test μ Ω) (h δ B : ℝ) : Prop where
  base : Samples (D (coord μ Ω s.T) h) u 6 B
  Y : Samples (D (coord μ Ω s.T) h) (D (coord μ Ω s.Y) h u) 6 B
  U : ∀ i, Samples (D (coord μ Ω s.T) h) (D (coord μ Ω (s.U i)) h u) 6 B
  Z : ∀ i, Samples (D (coord μ Ω s.T) h) (D (coord μ Ω (s.Z i)) h u) 6 (B/δ)

end
end OnePatch.Physical
