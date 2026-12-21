import IAStereo
import IRTime
import BRExp

namespace OnePatch.Physical.Geometry.Contour

open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Metric Glancing RayBall
variable [Fact (Module.finrank ℝ E = 2 + 1)] {p : Vel E} {g : Frame E}
    {φ : ℝ × (E × E) → E × E} {ρ : E → ℝ} {R : ℝ}

/-- A smooth flow in a frame, agreeing with the geodesic vector field on
the unit phase space over the open set in question. -/
structure UnitEvolution (g : Frame E) (φ : ℝ × (E × E) → E × E) (ρ : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  init : ∀ z, φ (0,z) = z
  speed : ∀ t z, ‖(φ (t,z)).2‖ = ‖z.2‖
  law : ∀ (t s : ℝ) (z : E × E), φ (s,φ (t,z)) = φ (t+s,z)
  ode : ∀ t z, ρ (φ (t,z)).1 < 0 → ‖z.2‖ = 1 →
    HasDerivAt (fun r => φ (r,z)) (geodesicField g (φ (t,z))) t
  time : ∀ z : E × E, ρ z.1 < 0 → ‖z.2‖ = 1 → TimesSpec g φ ρ z

/-- Nonsingularity of the travel-time and angle map. The differential
is taken using a nonzero unnormalised initial velocity. -/
def expFlow (φ : ℝ × (E × E) → E × E) (x : E) (w : E) :=
  (φ (‖w‖,(x,‖w‖⁻¹ • w))).1

/-- Forward segments with no conjugate endpoint. -/
def NoConjugate (φ : ℝ × (E × E) → E × E) (ρ : E → ℝ) : Prop :=
  ∀ (z : E × E), ρ z.1 < 0 → ‖z.2‖ = 1 → ∀ t : ℝ, 0 < t →
    (∀ r ∈ Icc 0 t, ρ (φ (r,z)).1 < 0) →
      (fderiv ℝ (expFlow φ z.1) (t • z.2)).IsInvertible

def phase (p : Vel E) (z : E × Angles) : E × E := (z.1,(anglesTo p z.2).val)
def readPhase (p : Vel E) (z : E × E) : E × Angles := (z.1,anglesFrom p z.2)
def motion (p : Vel E) (g : Frame E) (z : E × Angles) : E × Angles :=
  fderiv ℝ (readPhase p) (phase p z) (geodesicField g (phase p z))

theorem phase_smooth (p : Vel E) : ContDiff ℝ ∞ (phase p) :=
  contDiff_fst.prodMk (((angles_analytic p).of_le (by simp)).comp contDiff_snd)

theorem read_smooth (p : Vel E) {z : E × E} (hv : ‖z.2‖ = 1) (hn : z.2 ≠ p.val) :
    ContDiffAt ℝ ∞ (readPhase p) z :=
  contDiffAt_fst.prodMk ((angles_smooth p hv hn).comp z contDiffAt_snd)

theorem read_phase (p : Vel E) (z : E × Angles) : readPhase p (phase p z) = z :=
  Prod.ext rfl (angles_left p _)

theorem phase_read (p : Vel E) {z : E × E} (hv : ‖z.2‖ = 1) (hn : z.2 ≠ p.val) :
    phase p (readPhase p z) = z := Prod.ext rfl (angles_right p hv hn)

theorem phase_immersion (p : Vel E) (v : Angles) :
    Injective (fderiv ℝ (fun u => (anglesTo p u).val) v) :=
  injective_differential ((angles_analytic p).differentiable (by simp) v)
    ((angles_smooth p (anglesTo p v).property (angles_avoid p v)).differentiableAt (by simp))
    (Eventually.of_forall (angles_left p))

end
end OnePatch.Physical.Geometry.Contour
