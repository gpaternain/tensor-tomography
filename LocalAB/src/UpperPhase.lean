import UpperCoordinate
import UpperWeight

/-! Recover the weighted formula and the correction vector on all of
the domain required by the mass estimates. The constants are fixed
before the Gaussian width and the small geometric scales. -/
namespace OnePatch.Physical.Geometry
open Concrete MeasureTheory Curvature Complex Boxes
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

theorem euclidean_coordinates {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ∑ i, (x i)^2 = ‖x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs,sq_abs]

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [Fintype ι] [DecidableEq ι]
  {μ : Measure (Phase V)} {Λ : Set (Phase V)} {s : Form (Phase V) ι}
  {β : ι → Phase V} {a : Chart μ Λ s β}
  {S Y φ φ₀ W : Coef (Phase V)} {Z : ι → Coef (Phase V)}
  {u₀ z₀ : ι → ℝ} {y₀ d₀ c M σ q δ A h : ℝ} {e : V → ι → ℝ}

namespace UpperFrame
variable (r : UpperFrame a S Y Z u₀ z₀ φ φ₀ W y₀ d₀ c M σ q δ A)
    (u : BoxCoordinates a S Y Z e)
include r u

theorem formula {x : Phase V} (hx : x ∈ Λ) :
    W.val x =
      (((central a S Y Z u₀ z₀ y₀ d₀ x).re + q*(Boxes.energy x.1-‖x.2‖^2) +
        q*c^2*(‖x.2‖/(δ*A))^2 : ℝ) : ℂ) := by
  rw [r.weight]
  change φ₀.val x + (((q*c^2:ℝ):ℂ) / ((δ:ℂ)*(A:ℂ))^2) * a.a.betaSq.val x = _
  rw [u.beta hx,r.phase.identity x hx]
  change (((central a S Y Z u₀ z₀ y₀ d₀ x + (q:ℂ) *
    (penalty a.a s.r (cellEnergy S Y Z)).val x).re:ℝ):ℂ) + _ = _
  rw [Complex.add_re,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
    u.penalty_real hx]
  push_cast
  rw [div_pow]
  ring

theorem phaseBounds
    (hΛ : omega V c (δ*A) 1 ∪ outer V c (δ*A) ⊆ Λ)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    PhaseBounds c q δ A (graphShift ι (upperCost ι M)) s W (central a S Y Z u₀ z₀ y₀ d₀) :=
  ⟨fun _ hx => r.formula u (hΛ hx),fun _ hx => r.shift.graph hd hd' (hΛ hx)⟩

theorem allBounds
    (hΛ : omega V c (δ*A) 1 ∪ outer V c (δ*A) ⊆ Λ)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    WeightBounds s Λ W A (upperCost ι M) ∧
      PhaseBounds c q δ A (graphShift ι (upperCost ι M)) s W (central a S Y Z u₀ z₀ y₀ d₀) :=
  ⟨r.weightBounds,r.phaseBounds u hΛ hd hd'⟩

end UpperFrame

theorem FrameInput.inner_formula
    (r : FrameInput a S Y Z u₀ z₀ φ φ₀ W y₀ d₀ c M σ q δ A)
    (t : FrameSize ι c M σ q δ h A)
    (u : BoxCoordinates a S Y Z e) {x : Phase V} (hx : x ∈ Λ) :
    W.val x =
      (((central a S Y Z u₀ z₀ y₀ d₀ x).re + q*(Boxes.energy x.1-‖x.2‖^2) +
        q*c^2*(‖x.2‖/(δ*A))^2 : ℝ) : ℂ) :=
  (r.upper t).formula u hx

end
end OnePatch.Physical.Geometry
