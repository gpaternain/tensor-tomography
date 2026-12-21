import TraceAssembly
import ChangeChart
import SlopeExtensionData

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology MeasureTheory Boxes
open OnePatch.Geometry OnePatch.Elimination OnePatch.Boundary OnePatch.Projection OnePatch.Ray
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000

variable {E V W Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure (Coord Z)) [μ.IsAddHaarMeasure] (ν : Measure Z) [ν.IsAddHaarMeasure]
    (m : Measure (Site Z)) [m.IsAddHaarMeasure]


open Frequency Metric

/-- Forward and inverse changes of base and of projective velocity.
The same inverse functions are used to define the normalized difference. -/
structure ContactChart (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (ev : V → W →ₗ[ℝ] ℝ) (p : E × V) (s : E → ℝ) where
  χ : E → Space Z
  v : E × V → Velocity Z
  pull : E → (Velocity Z →L[ℝ] ℝ) →L[ℝ] W
  base : Space Z → E
  dir : Space Z × (ℝ × Z) → V
  scale : Space Z × (ℝ × Z) → ℝ
  back : Tendsto base (𝓝 0) (𝓝 p.1)
  backDir : Tendsto dir (𝓝 0) (𝓝 p.2)
  level : ∀ᶠ x in 𝓝 (0 : Space Z), s (base x) = x.1
  smooth : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ χ x
  smoothPull : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ pull x
  direction : Tendsto (fun x => (χ x.1, (v x).1⁻¹ • (v x).2)) (𝓝 p)
    (𝓝 ((0 : Space Z),(0 : ℝ × Z)))
  action : ∀ᶠ x in 𝓝 p, ∀ b : Velocity Z →L[ℝ] ℝ, ev x.2 (pull x.1 b) = b (v x)
  inverse : ∀ᶠ x in 𝓝 p, base (χ x.1) = x.1 ∧
    dir (χ x.1, (v x).1⁻¹ • (v x).2) = x.2 ∧
    (v x).1 * scale (χ x.1, (v x).1⁻¹ • (v x).2) = 1

variable {s : E → ℝ} {ev : V → W →ₗ[ℝ] ℝ} {p : E × V}
    {w : E × V → ℝ} {a : E → W} {A : Set V}

namespace ContactChart

def difference (C : ContactChart Z ev p s) (w : E × V → ℝ) (a : E → W)
    (y : Space Z) (z : ℝ × Z) : ℂ :=
  ↑(C.scale (y,z) * (w (C.base y,C.dir (y,z)) - ev (C.dir (y,z)) (a (C.base y))))

omit [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] [NormedSpace ℝ V] in
theorem negative (C : ContactChart Z ev p s) (ha : IsOpen A) (hp : p.2 ∈ A)
    (hz : ∀ᶠ x in 𝓝 p.1, s x < 0 → ∀ v ∈ A, w (x,v) - ev v (a x) = 0) :
    ∀ᶠ y in 𝓝 (0 : Space Z), y.1 < 0 → ∀ᶠ z in 𝓝 0, C.difference w a y z = 0 := by
  obtain ⟨B,hB,D,hD,h⟩ := mem_nhds_prod_iff.mp
    (show C.dir ⁻¹' A ∈ 𝓝 ((0 : Space Z),(0 : ℝ × Z)) from C.backDir (ha.mem_nhds hp))
  filter_upwards [C.back.eventually hz,C.level,hB] with y hy he hb
  intro hs
  filter_upwards [hD] with z hd
  have e := hy (he.trans_lt hs) _ (show C.dir (y,z) ∈ A from h ⟨hb,hd⟩)
  simp [difference,e]

omit [NormedSpace ℝ V] in
theorem representation (C : ContactChart Z ev p s)
    (data : Available μ ν (C.difference w a)) :
    Nonempty (Representation μ ν w ev p a) := by
  refine ⟨C.difference w a,C.χ,C.v,C.pull,C.smooth,C.smoothPull,C.direction,?_,C.action,?_,data⟩
  · filter_upwards [C.inverse] with x hx
    exact left_ne_zero_of_mul (hx.2.2.trans_ne one_ne_zero)
  filter_upwards [C.inverse] with x hx
  simp only [Laurent.extend,difference,hx.1,hx.2.1]
  norm_num [Complex.real_smul,← mul_assoc,hx.2.2]

end ContactChart

/-- No contour or localized transport input. The freely shrunk neighbourhood
must support a slope extension, the ordinary real equation, and cells. -/
def Prepared (μ : Measure (Coord Z)) [μ.IsAddHaarMeasure]
    (ν : Measure Z) [ν.IsAddHaarMeasure] (F : Space Z → ℝ × Z → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∃ (T ρ r : ℝ) (P : Space Z → FormalMultilinearSeries ℝ (ℝ × Z) ℂ)
    (k : ℕ) (L : (ℝ × Z) →L[ℝ] (Fin k → ℂ))
    (W : Space Z × (Fin k → ℂ) → ℂ)
    (j : ℕ) (spray : Fin j → Monomial (Site Z)),
    r ≤ ε ∧ ∃ g : Extension T ρ r F P L W,
      (∀ z : ℝ, ∀ᶠ x : Site Z × ℝ in 𝓝 (0,z), (field spray x).1.1.1 = 1) ∧
      RealPDE spray (ball 0 r) (tail F) ∧ CellProblem μ ν g.positive r P

omit [NormedSpace ℝ V] in
theorem realize_contact (ivp : SmoothIVP (Site Z))
    (ha : IsOpen A) (hp : p.2 ∈ A)
    (hz : ∀ᶠ x in 𝓝 p.1, s x < 0 → ∀ v ∈ A, w (x,v) - ev v (a x) = 0)
    (C : ContactChart Z ev p s)
    (analysis : Prepared μ ν (C.difference w a)) :
    Nonempty (Representation μ ν w ev p a) := by
  obtain ⟨ε,hε,sub⟩ := Metric.eventually_nhds_iff.mp (C.negative ha hp hz)
  obtain ⟨T,ρ,r,P,k,L,G,j,spray,hr,g,speed,pde,cell⟩ := analysis ε hε
  exact C.representation μ ν (g.exterior.available ivp g.samples
    (fun x z => by simp [ContactChart.difference])
    (fun _ hx => sub ((mem_ball.mp hx).trans_le hr)) speed pde cell)

end
end OnePatch.Physical.Geometry.Contour
