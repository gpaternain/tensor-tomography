import TailPaired

/-! Componentwise bounds for the three spray families, uniform over
every assignment of prices. The full original ordering is TailData.y. -/
namespace OnePatch.Physical.Geometry.TailData
open Concrete MeasureTheory Curvature Complex Perturbation
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  {μ : Measure X} [μ.IsAddHaarMeasure] {Ω : Set X} {s : Form X ι}
  {β : ι → X} {W : Coef X} {M σ h A : ℝ}
  (d : TailData s β Ω W M σ h A)
  (c : Normal.DualTail (μ := μ) (Ω := Ω) s h A W → ℝ)
  (i : Normal.DualTail (μ := μ) (Ω := Ω) s h A W)

include d

theorem f : Jet Ω (tang s) 3
    (Normal.fSpray (Normal.remainder s h A W) c i).a (tailCap M * σ) :=
  (d.ordered μ i.1).pair_real (Normal.short_rem s A W μ Ω h i.1) d.hh d.hh' i.2 (c i)

theorem g : Jet Ω (tang s) 3
    (Normal.gSpray (Normal.remainder s h A W) c i).a (tailCap M * σ * (A+h)) :=
  (d.ordered μ i.1).pair_imag (Normal.short_rem s A W μ Ω h i.1) d.hh d.hh' d.ha i.2 (c i)

theorem z : Jet Ω (full s β) 3
    (Normal.adjFamily (Normal.remainder s h A W) c i).a (tailCap M * σ) :=
  ((d.ordered μ i.1).star (Normal.short_rem s A W μ Ω h i.1) d.hh d.hh' i.2 (c i)).1.lower
    (by decide)

end
end OnePatch.Physical.Geometry.TailData
