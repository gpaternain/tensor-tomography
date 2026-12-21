import RChartJets

/-! The rescaled polynomial on the real slice of the chart agrees
with the actual geodesic acceleration. -/
namespace OnePatch.Physical.Geometry.Contour.BoxFrame
open Recenter Boxes Concrete Set Metric MeasureTheory NormalTail
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 190000

variable {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {a : ℝ} {E : ι → V} {e : V →ₗ[ℝ] (ι → ℝ)} {A : Acceleration V}
    {hA : ContDiff ℝ ∞ A}

def slope (e : V →ₗ[ℝ] (ι → ℝ)) (i : Index V a) : ι → Coef (Phase V) :=
  SprayPoly.slope (fun k => scalar (U e k)) (fun k => scalar (B e k))
    (e i.val.2.2.2.1) (depth a i.val)

theorem slope_eval (i : Index V a) (x : Phase V) (k : ι) :
    (slope e i k).val x = (e (complexPlace i x).2.1 k : ℂ) +
      Complex.I * (e (complexPlace i x).2.2 k : ℂ) := by
  change ((e i.val.2.2.2.1 k : ℂ) * 1 +
    (depth a i.val : ℂ)*((e x.1.2.2.2.1 k : ℂ) + Complex.I * (e x.2 k : ℂ))) =
    (e (i.val.2.2.2.1 + depth a i.val • x.1.2.2.2.1) k : ℂ) +
      Complex.I * (e (depth a i.val • x.2) k : ℂ)
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Complex.ofReal_add,Complex.ofReal_mul]
  ring

theorem slope_real (i : Index V a) (x : Coord V) (k : ι) :
    (slope e i k).val (x,0) = (e (spatial (place a i.val x)).2 k : ℂ) := by
  rw [slope_eval]
  have hz : (complexPlace i (x,0)).2.2 = 0 := smul_zero _
  rw [hz,map_zero]
  simp only [Pi.zero_apply,Complex.ofReal_zero,mul_zero,add_zero]
  rfl

theorem velocity_real (i : Index V a) (x : Coord V) (t : Coef (Phase V)) (u : ℝ)
    (ht : t.val (x,0) = (u : ℂ)) (k : SprayPoly.Slot ι) :
    (SprayPoly.V (slope e i) t k).val (x,0) =
    (component e k (1,u,(spatial (place a i.val x)).2) : ℂ) := by
  rcases k with b | k
  · cases b
    · exact ht
    · exact Complex.ofReal_one.symm
  · exact slope_real i x k

private theorem evalSum {X J : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype J]
    (f : J → Coef X) (x : X) :
    (∑ k, f k : Coef X).val x = ∑ k, (f k).val x := by
  let ev := (LinearMap.proj x : (X → ℂ) →ₗ[ℂ] ℂ).comp (Concrete.smooth X).toSubmodule.subtype
  exact map_sum ev f Finset.univ

variable [Fintype ι] [DecidableEq ι]

theorem accel_real (o : Ortho E e) (i : Index V a) (x : Coord V)
    (t : Coef (Phase V)) (u : ℝ) (ht : t.val (x,0) = (u : ℂ)) (k : SprayPoly.Slot ι) :
    let y := spatial (place a i.val x)
    (SprayPoly.G (gamma E e hA i) (slope e i) t k).val (x,0) =
    (component e k (diagonalAcceleration A y.1 (1,u,y.2)) : ℂ) := by
  intro y
  rw [diagonalAcceleration,← NormalTail.evaluate o.span]
  simp only [SprayPoly.G,evalSum,Complex.ofReal_sum,Complex.ofReal_neg,Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  change -((gamma E e hA i k j l).val (x,0) *
    (SprayPoly.V (slope e i) t j).val (x,0) * (SprayPoly.V (slope e i) t l).val (x,0)) = _
  rw [gamma_eval,velocity_real i x t u ht,velocity_real i x t u ht]
  rfl

end
end OnePatch.Physical.Geometry.Contour.BoxFrame
