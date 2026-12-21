import RChartSpray
import RCellSymbol

namespace OnePatch.Physical.Geometry.Contour.BoxFrame
open Recenter Boxes Concrete Set Metric MeasureTheory
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 200000

variable {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : ℝ} {n : ℕ}

theorem at_phase (f : Fin n → Coef (Phase V)) (t : Coef (Phase V)) (x : Phase V) :
    (SprayPoly.eval f t).val x = ∑ j, (f j).val x * (t.val x)^j.val := by
  let ev := (LinearMap.proj x : (Phase V → ℂ) →ₗ[ℂ] ℂ).comp
    (Concrete.smooth (Phase V)).toSubmodule.subtype
  change ev (∑ j, f j * t ^ j.val) = _
  rw [map_sum]
  rfl

theorem symbol_sum [Fintype ι] (s : Form (Phase V) ι) (i : Index V a) (x : Phase V)
    (z u w : ℂ) (D : Phase V → ℂ) (t : Coef (Phase V)) (ht : t.val x = -z) :
    let k := -Complex.I * ((Recenter.R i)⁻¹:ℝ)
    cellSymbol s i x z u w D = k * (D s.S + z * D s.Y +
      (∑ j, (s.b j).val x * D (s.Z j)) + (∑ j, (SprayPoly.eval (fun l => s.g (j,l)) t).val x *
        D (s.U j)) + (SprayPoly.eval s.q t).val x*w) + (SprayPoly.eval s.c t).val x*u := by
  intro k
  have hb : ∑ j, (s.b j).val x * (k * D (s.Z j)) =
      k * ∑ j, (s.b j).val x * D (s.Z j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hv {n : ℕ} (f : Fin n → Coef (Phase V)) (v b : ℂ) :
      ∑ j, (f j).val x * (b * ((-z)^j.val * v)) = b * ((SprayPoly.eval f t).val x * v) := by
    rw [at_phase,ht,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hg : (∑ p, (s.g p).val x * (k * ((-z)^p.2.val * D (s.U p.1)))) =
      k * ∑ j, (SprayPoly.eval (fun l => s.g (j,l)) t).val x * D (s.U j) := by
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hv (fun l => s.g (j,l)) (D (s.U j)) k
  have hc := hv s.c u 1
  simp only [one_mul] at hc
  unfold cellSymbol
  dsimp only
  rw [hb,hv s.q w k,hg,hc]
  ring

end
end OnePatch.Physical.Geometry.Contour.BoxFrame
