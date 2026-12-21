import JetLineWeight
import WideInput

/-! Freeze the base and the imaginary slope on a translated real line.
The sheared centre remains real. All changes appear in the radial and
complex slope polynomials of Reflected.Line. -/
namespace OnePatch.Physical.Geometry.Contour
open Boxes Topology Concrete Filter Set Metric MeasureTheory Reflected Complex
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [Fintype ι] [DecidableEq ι]
  {μ : Measure (Phase V)} {Λ : Set (Phase V)} {s : Form (Phase V) ι}
  {β : ι → Phase V} {a : Chart μ Λ s β}
  {S Y φ φ₀ W : Coef (Phase V)} {Z : ι → Coef (Phase V)}
  {u₀ z₀ : ι → ℝ} {y₀ d₀ c M σ q δ A h τ : ℝ} {e : V →ₗ[ℝ] (ι → ℝ)}
  {u : V} {D : Set (Phase V)}


def lineCentre (e : V →ₗ[ℝ] (ι → ℝ)) (u₀ z₀ : ι → ℝ) (y₀ d₀ : ℝ) (p : Phase V) :=
  1-p.1.1 - (2*y₀*p.1.2.1 + d₀*p.1.2.1^2 +
    ∑ j, (2*z₀ j * (u₀ j*p.1.1 + d₀*e p.1.2.2.1 j) +
      d₀*(u₀ j*p.1.1 + d₀*e p.1.2.2.1 j)^2))

theorem centre_value (r : BoxCoordinates a S Y Z (e : V → ι → ℝ))
    {p : Phase V} (hp : p ∈ Λ) :
    (cellCentre S Y Z u₀ z₀ y₀ d₀).val p = (lineCentre e u₀ z₀ y₀ d₀ p : ℂ) := by
  let ev := (LinearMap.proj p : (Phase V → ℂ) →ₗ[ℂ] ℂ).comp
    (smooth (Phase V)).toSubmodule.subtype
  change 1-S.val p - (2*(y₀:ℂ)*Y.val p + (d₀:ℂ)*Y.val p^2 +
    ev (∑ j, pairTerm (z₀ j) d₀ (sheared (u₀ j) d₀ S (Z j)))) = _
  rw [r.ss p hp,r.yy p hp,map_sum]
  unfold lineCentre
  push_cast
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  change 2*(z₀ j:ℂ)*((u₀ j:ℂ)*S.val p + (d₀:ℂ)*(Z j).val p) +
      (d₀:ℂ)*((u₀ j:ℂ)*S.val p + (d₀:ℂ)*(Z j).val p)^2 = _
  rw [r.ss p hp,r.zz j p hp]

def phaseLine (D : Set (Phase V)) (s : Form (Phase V) ι) {β : ι → Phase V}
    (a : Chart μ Λ s β) (S Y : Coef (Phase V)) (Z : ι → Coef (Phase V))
    (u₀ z₀ : ι → ℝ) (y₀ d₀ τ : ℝ) (d : ι → ℝ) : Reflected.Line (↥D) ι where
  r := ⟨fun p => p.val.1.2.2.2.2,by fun_prop⟩
  B := fun j => ⟨fun p => (complexSlope a.a j).val p.val,
    (coeff_smooth _).continuous.comp continuous_subtype_val⟩
  dstar := ⟨fun p => ((cellCentre S Y Z u₀ z₀ y₀ d₀).val p.val).re,
    Complex.continuous_re.comp ((coeff_smooth _).continuous.comp continuous_subtype_val)⟩
  E := ⟨fun p => p.val.1.1^2 + p.val.1.2.1^2 + ‖p.val.1.2.2.1‖^2,by fun_prop⟩
  d₀ := d₀
  u₀ := u₀
  a := τ
  e := d

theorem phaseLine_slope (r : BoxCoordinates a S Y Z (e : V → ι → ℝ))
    {p : D} (hp : p.val ∈ Λ) {y : ℝ}
    (ht : p.val + y • (Boxes.shift τ u,(0:V)) ∈ Λ) (j : ι) :
    (complexSlope a.a j).val (p.val + y • (Boxes.shift τ u,(0:V))) =
      Reflected.slope (phaseLine D s a S Y Z u₀ z₀ y₀ d₀ τ (e u)) j (y,p) := by
  let x := p.val + y • (Boxes.shift τ u,(0:V))
  change (a.a.u j).val x + I * (a.a.β j).val x =
    ((a.a.u j).val p.val + I * (a.a.β j).val p.val) + (y:ℂ) * (e u j:ℂ)
  rw [r.uu j x ht,r.bb j x ht,r.uu j _ hp,r.bb j _ hp]
  simp [x,Boxes.shift,map_add,map_smul]
  ring

theorem phaseLine_den (r : BoxCoordinates a S Y Z (e : V → ι → ℝ))
    {p : D} (hp : p.val ∈ Λ) {y : ℝ}
    (ht : p.val + y • (Boxes.shift τ u,(0:V)) ∈ Λ) :
    (denominator a.a (cellCentre S Y Z u₀ z₀ y₀ d₀) u₀ d₀).val
        (p.val + y • (Boxes.shift τ u,(0:V))) =
      den (phaseLine D s a S Y Z u₀ z₀ y₀ d₀ τ (e u)) (y,p) := by
  rw [denominator_value,centre_value r ht]
  unfold den
  congr 1
  · change _ = (((cellCentre S Y Z u₀ z₀ y₀ d₀).val p.val).re : ℂ)
    rw [centre_value r hp,Complex.ofReal_re]
    simp [lineCentre,Boxes.shift]
  apply Finset.sum_congr rfl
  intro j _
  rw [phaseLine_slope (u₀ := u₀) (z₀ := z₀) (y₀ := y₀) (d₀ := d₀) r hp ht j]
  rfl

end
end OnePatch.Physical.Geometry.Contour
