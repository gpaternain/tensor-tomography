import CoreBoxes
import RealDensity
import FixedWidth

/-! On the real slope slice the denominator of the complex weight is
exactly the ratio of the physical and central depths. The identity
does not require a positive lower bound for the physical depth. -/
namespace OnePatch.Physical.Geometry
open Recenter Concrete MeasureTheory Complex Boxes
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Fintype ι] {e : V →ₗ[ℝ] (ι → ℝ)} {a₀ : ℝ} {x : Coord V}

def depthPair (e : V →ₗ[ℝ] (ι → ℝ)) (d : ℝ) (u v : V) : ℝ :=
  ∑ j, (2 * e u j * e v j + d * (e v j)^2)

theorem depthPair_eq (he : ∀ v, ∑ j, (e v j)^2 = ‖v‖^2) (d : ℝ) (u v : V) :
    ‖u + d • v‖^2 = ‖u‖^2 + d * depthPair e d u v := by
  rw [← he,← he,depthPair,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem depth_ratio (he : ∀ v, ∑ j, (e v j)^2 = ‖v‖^2) (i : Recenter.Index V a₀)
    (x : Coord V) :
    let d := depth a₀ i.val
    depth a₀ (place a₀ i.val x) / d =
      1 - x.1 - (2 * i.val.2.1 * x.2.1 + d*x.2.1^2 +
        depthPair e d i.val.2.2.1 (x.1 • i.val.2.2.2.1 + d • x.2.2.1)) -
        depthPair e d i.val.2.2.2.1 x.2.2.2.1 := by
  intro d
  have hd : 0 < d := i.property.pos
  have hx : d = a₀ - i.val.1 - i.val.2.1^2 - ‖i.val.2.2.1‖^2 - ‖i.val.2.2.2.1‖^2 := rfl
  rw [div_eq_iff hd.ne']
  change a₀ - (i.val.1+d*x.1) - (i.val.2.1+d*x.2.1)^2 -
    ‖i.val.2.2.1 + d • (x.1 • i.val.2.2.2.1 + d • x.2.2.1)‖^2 -
    ‖i.val.2.2.2.1 + d • x.2.2.2.1‖^2 = _
  rw [depthPair_eq he,depthPair_eq he]
  linarith only [hx]

variable [MeasurableSpace V] [DecidableEq ι]
  {μ : Measure (Phase V)} {Λ : Set (Phase V)} {s : Form (Phase V) ι}
  {β : ι → Phase V} {a : Chart μ Λ s β}
  {S Y : Coef (Phase V)} {Z : ι → Coef (Phase V)}
  {u₀ z₀ : ι → ℝ} {y₀ d₀ : ℝ}

omit [MeasurableSpace V] [DecidableEq ι] in
theorem eval_depth_pair (d : ℝ) (u v : V) (F : ι → Coef (Phase V))
    (hf : ∀ j, (F j).val (x,0) = (e v j:ℂ)) :
    (∑ j, pairTerm (e u j) d (F j) : Coef (Phase V)).val (x,0) =
      (depthPair e d u v : ℂ) := by
  let ev := (LinearMap.proj (x,(0:V)) : (Phase V → ℂ) →ₗ[ℂ] ℂ).comp
    (smooth (Phase V)).toSubmodule.subtype
  change ev (∑ j, pairTerm (e u j) d (F j)) = _
  rw [map_sum,depthPair,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (2*(e u j:ℂ))*(F j).val (x,0) + (d:ℂ)*((F j).val (x,0))^2 = _
  rw [hf]
  push_cast
  rfl

namespace BoxCoordinates
variable (r : BoxCoordinates a S Y Z (e : V → ι → ℝ)) (i : Recenter.Index V a₀)
    (hx : (x,(0:V)) ∈ Λ)
include r hx

theorem shear_real (u : V) (d : ℝ) (j : ι) :
    (sheared (e u j) d S (Z j)).val (x,0) = (e (x.1 • u + d • x.2.2.1) j : ℂ) := by
  change (e u j:ℂ) * S.val (x,0) + (d:ℂ) * (Z j).val (x,0) = _
  rw [r.ss _ hx,r.zz j _ hx,map_add,map_smul,map_smul,
    Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  push_cast
  ring

theorem slope_zero (j : ι) :
    (complexSlope a.a j).val (x,0) = (e x.2.2.2.1 j : ℂ) := by
  change (a.a.u j).val (x,0) + I * (a.a.β j).val (x,0) = _
  rw [r.uu j _ hx,r.bb j _ hx]
  simp

theorem denominator_real :
    let d := depth a₀ i.val
    let u := i.val.2.2.2.1
    let z := i.val.2.2.1
    let y := i.val.2.1
    (denominator a.a (cellCentre S Y Z (e u) (e z) y d) (e u) d).val (x,0) =
      ((depth a₀ (place a₀ i.val x) / d : ℝ):ℂ) := by
  intro d u z y
  rw [depth_ratio (e := e) r.norm i x]
  change (1:ℂ) - S.val (x,0) -
    (2*(y:ℂ)*Y.val (x,0) + (d:ℂ)*Y.val (x,0)^2 +
      (∑ j, pairTerm (e z j) d (sheared (e u j) d S (Z j)) : Coef (Phase V)).val (x,0)) -
    (∑ j, pairTerm (e u j) d (complexSlope a.a j) : Coef (Phase V)).val (x,0) = _
  rw [eval_depth_pair d z _ _ (r.shear_real hx u d),eval_depth_pair d u _ _ (r.slope_zero hx),
    r.ss _ hx,r.yy _ hx]
  push_cast
  rfl

theorem central_real (hu : u₀ = e i.val.2.2.2.1) (hz : z₀ = e i.val.2.2.1)
    (hy : y₀ = i.val.2.1) (hd : d₀ = depth a₀ i.val) :
    central a S Y Z u₀ z₀ y₀ d₀ (x,0) = (centralReal a₀ i.val x : ℂ) := by
  rw [central,hu,hz,hy,hd,r.denominator_real i hx,r.rr _ hx,centralReal]
  push_cast
  rfl

end BoxCoordinates
end
end OnePatch.Physical.Geometry
