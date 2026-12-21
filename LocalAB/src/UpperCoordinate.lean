import OrderedChoice
import ScaleFrame

/-! Coordinate identities for the three vector blocks of the physical
box. Only preservation of squared norms is used. -/
namespace OnePatch.Physical.Geometry
open Concrete MeasureTheory Curvature Complex Boxes
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [Fintype ι] [DecidableEq ι]
  {μ : Measure (Phase V)} {Λ : Set (Phase V)} {s : Form (Phase V) ι}
  {β : ι → Phase V} {a : Chart μ Λ s β}
  {S Y : Coef (Phase V)} {Z : ι → Coef (Phase V)}
  {u₀ z₀ : ι → ℝ} {y₀ d₀ : ℝ}

structure BoxCoordinates (a : Chart μ Λ s β) (S Y : Coef (Phase V))
    (Z : ι → Coef (Phase V)) (e : V → ι → ℝ) : Prop where
  norm : ∀ x, ∑ i, (e x i)^2 = ‖x‖^2
  ss : ∀ x ∈ Λ, S.val x = (x.1.1 : ℂ)
  yy : ∀ x ∈ Λ, Y.val x = (x.1.2.1 : ℂ)
  rr : ∀ x ∈ Λ, s.r.val x = (x.1.2.2.2.2 : ℂ)
  zz : ∀ i x, x ∈ Λ → (Z i).val x = (e x.1.2.2.1 i : ℂ)
  uu : ∀ i x, x ∈ Λ → (a.a.u i).val x = (e x.1.2.2.2.1 i : ℂ)
  bb : ∀ i x, x ∈ Λ → (a.a.β i).val x = (e x.2 i : ℂ)

def central (a : Chart μ Λ s β) (S Y : Coef (Phase V))
    (Z : ι → Coef (Phase V)) (u₀ z₀ : ι → ℝ) (y₀ d₀ : ℝ) (x : Phase V) :=
  (s.r.val x)^2 / ((denominator a.a (cellCentre S Y Z u₀ z₀ y₀ d₀) u₀ d₀).val x)^4

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [DecidableEq ι] in
theorem eval_sum_sq (f : ι → Coef X) (x : X) :
    (∑ i, (f i)^2 : Coef X).val x = ∑ i, ((f i).val x)^2 := by
  let ev := (LinearMap.proj x : (X → ℂ) →ₗ[ℂ] ℂ).comp (smooth X).toSubmodule.subtype
  change ev (∑ i, (f i)^2) = _
  rw [map_sum]
  rfl

theorem complex_square (u v : ℝ) :
    (((u:ℂ) + I*(v:ℂ))^2).re = u^2 - v^2 := by
  simp only [sq,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    I_re,I_im,ofReal_re,ofReal_im]
  ring

end

namespace BoxCoordinates
variable {e : V → ι → ℝ} (r : BoxCoordinates a S Y Z e)
    {x : Phase V} (hx : x ∈ Λ)
include r hx

theorem beta : a.a.betaSq.val x = (‖x.2‖^2:ℝ) := by
  rw [Coordinates.betaSq,eval_sum_sq,← r.norm x.2,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [r.bb i x hx,Complex.ofReal_pow]

theorem energy_real :
    (cellEnergy S Y Z).val x =
      ((x.1.1^2 + x.1.2.1^2 + ‖x.1.2.2.1‖^2:ℝ):ℂ) := by
  change S.val x ^ 2 + Y.val x ^ 2 + (∑ i, (Z i)^2 : Coef (Phase V)).val x = _
  rw [eval_sum_sq,r.ss x hx,r.yy x hx,← r.norm x.1.2.2.1]
  simp only [Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_pow,r.zz _ x hx]

theorem slope_real :
    (∑ i, ((complexSlope a.a i).val x)^2).re = ‖x.1.2.2.2.1‖^2 - ‖x.2‖^2 := by
  rw [Complex.re_sum,← r.norm x.2,← r.norm x.1.2.2.2.1,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (( (a.a.u i).val x + I * (a.a.β i).val x)^2).re = _
  rw [r.uu i x hx,r.bb i x hx,complex_square]

theorem penalty_real :
    ((penalty a.a s.r (cellEnergy S Y Z)).val x).re = energy x.1 - ‖x.2‖^2 := by
  change ((s.r.val x - 1)^2 + (cellEnergy S Y Z).val x +
    (∑ i, (complexSlope a.a i)^2 : Coef (Phase V)).val x).re = _
  rw [eval_sum_sq,r.energy_real hx,r.rr x hx,Complex.add_re,r.slope_real hx,
    Complex.add_re,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_pow,
    Complex.ofReal_re,Complex.ofReal_re]
  unfold energy
  ring

end BoxCoordinates

end
end OnePatch.Physical.Geometry
