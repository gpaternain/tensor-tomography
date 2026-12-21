import RChartCR
import RChartSpray

/-! Holomorphic dependence of the explicit coefficients in the slope. -/
namespace OnePatch.Physical.Geometry.Contour.BoxFrame
open Recenter Boxes Concrete Set Metric MeasureTheory NormalTail Filter Topology
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 210000

variable {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {a : ℝ} {E : ι → V} {e : V →ₗ[ℝ] (ι → ℝ)} {A : Acceleration V}
    {D : Set (Phase V)}

omit [FiniteDimensional ℝ V] in
theorem cr_of_line (f : Coef (Phase V))
    (h : ∀ p : Phase V, ∀ u : V, DifferentiableAt ℂ (fun z => f.val (verticalShift u z p)) 0) :
    CR D f.val := by
  refine ⟨coeff_smooth f,?_⟩
  intro x _ u
  exact (vertical_complex (u := u) ((coeff_smooth f).differentiable (by simp) x)).mp (h x u)

theorem cr_gamma (hA : ContDiff ℝ ∞ A) (i : Index V a) (j k l : SprayPoly.Slot ι) :
    CR D (gamma E e hA i j k l).val := by
  apply cr_of_line
  intro p u
  simp_rw [gamma_eval,vertical_place]
  change DifferentiableAt ℂ (fun _ : ℂ => (symbols A E e j k l (complexPlace i p).1 : ℂ)) 0
  exact differentiableAt_const _

theorem cr_beta (j : ι) :
    CR D (SprayPoly.B (fun k => scalar (U e k)) (fun k => scalar (B e k)) j).val := by
  apply cr_of_line
  intro p u
  have eq : (fun z : ℂ => (SprayPoly.B (fun k => scalar (U e k)) (fun k => scalar (B e k)) j).val
      (verticalShift u z p)) = fun z => (e p.1.2.2.2.1 j : ℂ) + Complex.I * (e p.2 j : ℂ) +
        z * (e u j : ℂ) := by
    funext z
    change (e (p.1.2.2.2.1 + z.re • u) j : ℂ) + Complex.I*(e (p.2 + z.im • u) j : ℂ) = _
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_add]
    calc
      _ = (e p.1.2.2.2.1 j : ℂ) + Complex.I * (e p.2 j : ℂ) +
          ((z.re : ℂ) + (z.im : ℂ) * Complex.I) * (e u j : ℂ) := by ring
      _ = _ := by rw [Complex.re_add_im]
  rw [eq]
  exact (differentiableAt_const _).add (differentiableAt_id.mul_const _)

theorem cr_slope (i : Index V a) (j : ι) : CR D (slope e i j).val :=
  ((CR.const 1).scale (e i.val.2.2.2.1 j : ℂ)).add
    ((cr_beta (e := e) j).scale (depth a i.val : ℂ))

variable [Fintype ι]

theorem cr_accel (hA : ContDiff ℝ ∞ A) (i : Index V a) (k : SprayPoly.Slot ι) (l : Fin 3) :
    CR D (SprayPoly.accel (gamma E e hA i) (slope e i) k l).val := by
  have hb (j : SprayPoly.Slot ι) : CR D (SprayPoly.factor (slope e i) j).val := by
    rcases j with b | j
    · cases b
      · exact CR.const (-1)
      · exact CR.const 1
    · exact cr_slope i j
  apply CR.sum_coef
  intro j
  apply CR.sum_coef
  intro m
  unfold SprayPoly.piece
  split
  · exact (((cr_gamma (E := E) (e := e) hA i k j m).mul (hb j)).mul (hb m)).neg
  · exact CR.const 0

theorem cr_operator {f : Phase V → ℂ} (hf : CR D f) (ho : IsOpen D)
    (hA : ContDiff ℝ ∞ A) (i : Index V a) (h m : ℝ) :
    CR D (cellOperator (cellForm E e (gamma E e hA i) i h m) h f) := by
  have ha := cr_accel (D := D) (E := E) (e := e) hA i
  have hq (j : Fin 4) : CR D (SprayPoly.qRaw (gamma E e hA i) (slope e i) j).val := by
    fin_cases j
    · exact ha _ _
    · exact (ha _ _).add (ha _ _)
    · exact (ha _ _).add (ha _ _)
    · exact ha _ _
  apply hf.operator ho
  · apply cr_of_line
    intro p u
    change DifferentiableAt ℂ (fun _ : ℂ => ((p.1.2.2.2.2 + 0 : ℝ) : ℂ)) 0
    exact differentiableAt_const _
  · exact fun j => cr_beta (e := e) j
  · exact fun j => (hq j).scale _
  · exact fun j => (ha (.inr j.1) j.2).sub
      ((cr_slope (e := e) i j.1).mul (ha SprayPoly.S j.2))
  · exact fun j => (((ha SprayPoly.S j).scale _).scale _).scale _

end
end OnePatch.Physical.Geometry.Contour.BoxFrame
