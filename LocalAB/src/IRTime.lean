import IRRoot
namespace OnePatch.Physical.Geometry.Contour.RayBall
open Set Filter Topology Function Metric OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Projection OnePatch.Ray Glancing
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : Frame E} {φ : ℝ × (E × E) → E × E} {R : ℝ}

variable {ρ : E → ℝ} {O : Set E} {z : E × E}

def Escape (φ : ℝ × (E × E) → E × E) (ρ : E → ℝ) : Prop :=
  ∀ z : E × E, ρ z.1 < 0 → ‖z.2‖ = 1 →
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ 0 < ρ (φ (a,z)).1 ∧ 0 < ρ (φ (b,z)).1

def Segment (φ : ℝ × (E × E) → E × E) (ρ : E → ℝ) (z : E × E) (p : ℝ × ℝ) : Prop :=
  p.1 < 0 ∧ 0 < p.2 ∧ ρ (φ (p.1,z)).1 = 0 ∧ ρ (φ (p.2,z)).1 = 0 ∧
    ∀ t ∈ Ioo p.1 p.2, ρ (φ (t,z)).1 < 0

def times (φ : ℝ × (E × E) → E × E) (ρ : E → ℝ) (z : E × E) : ℝ × ℝ :=
  Classical.epsilon (Segment φ ρ z)

def entry (φ : ℝ × (E × E) → E × E) (ρ : E → ℝ) (z : E × E) : E × E :=
  φ ((times φ ρ z).1,z)

structure TimesSpec (g : Frame E) (φ : ℝ × (E × E) → E × E) (ρ : E → ℝ) (z : E × E) : Prop where
  span : Segment φ ρ z (times φ ρ z)
  smooth : ContDiffAt ℝ ∞ (times φ ρ) z
  enter : ContDiffAt ℝ ∞ (entry φ ρ) z
  inward : along g ρ (entry φ ρ z) < 0
  shift : ∀ t ∈ Ioo (times φ ρ z).1 (times φ ρ z).2,
    times φ ρ (φ (t,z)) = ((times φ ρ z).1-t,(times φ ρ z).2-t)
  constant : ∀ t ∈ Ioo (times φ ρ z).1 (times φ ρ z).2, entry φ ρ (φ (t,z)) = entry φ ρ z


end
end OnePatch.Physical.Geometry.Contour.RayBall
