import RChartPolynomial

/-! All three physical polynomials agree on the real slope with the
projective field used to obtain the cone equation. The radial argument
is negated, and the scalar receives the factor -i h d for rank two. -/
namespace OnePatch.Physical.Geometry.Contour.BoxFrame
open Recenter Boxes Concrete Set Metric MeasureTheory NormalTail
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 190000

variable {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Fintype ι] [DecidableEq ι]
    {a : ℝ} {E : ι → V} {e : V →ₗ[ℝ] (ι → ℝ)} {A : Acceleration V}

theorem real_polynomials (o : Ortho E e) (hA : ContDiff ℝ ∞ A) (i : Index V a)
    (h : ℝ) (x : Coord V) (t : Coef (Phase V)) (u : ℝ) (ht : t.val (x,0) = -(u:ℂ)) :
    let y := spatial (place a i.val x)
    let w := diagonalAcceleration A y.1 (1,u,y.2)
    let p := projectiveField (y,u) w
    let d := depth a i.val
    let s := cellForm E e (gamma E e hA i) i h 2
    (SprayPoly.eval s.q t).val (x,0) = (d : ℂ) * (p.2 : ℂ) ∧
    (∀ j, (SprayPoly.eval (fun l => s.g (j,l)) t).val (x,0) = (e p.1.2 j : ℂ)) ∧
    (SprayPoly.eval s.c t).val (x,0) =
      -Complex.I * (h:ℂ) * (d:ℂ) * (w.1:ℂ) := by
  intro y w p d s
  let Γ := gamma E e hA i
  let b := slope e i
  have hv : (-t).val (x,0) = (u:ℂ) := (congrArg Neg.neg ht).trans (neg_neg _)
  have hs : (SprayPoly.G Γ b (-t) SprayPoly.S).val (x,0) = (w.1 : ℂ) :=
    accel_real o i x _ _ hv _
  have hy : (SprayPoly.G Γ b (-t) SprayPoly.Y).val (x,0) = (w.2.1 : ℂ) :=
    accel_real o i x _ _ hv _
  have hz (j : ι) : (SprayPoly.G Γ b (-t) (.inr j)).val (x,0) = (e w.2.2 j : ℂ) :=
    accel_real o i x _ _ hv _
  refine ⟨?_,?_,?_⟩
  · change (SprayPoly.eval (SprayPoly.q Γ b d) t).val (x,0) = _
    rw [SprayPoly.q_eq]
    change (d:ℂ)*((SprayPoly.G Γ b (-t) SprayPoly.Y).val (x,0) -
      (-t).val (x,0)*(SprayPoly.G Γ b (-t) SprayPoly.S).val (x,0)) =
      (d:ℂ)*((w.2.1 - w.1*u : ℝ) : ℂ)
    rw [hs,hy,hv,Complex.ofReal_sub,Complex.ofReal_mul,mul_comm (u:ℂ)]
  · intro j
    change (SprayPoly.eval (fun l => SprayPoly.g Γ b (j,l)) t).val (x,0) = _
    rw [SprayPoly.g_eq]
    change (SprayPoly.G Γ b (-t) (.inr j)).val (x,0) -
      (slope e i j).val (x,0)*(SprayPoly.G Γ b (-t) SprayPoly.S).val (x,0) =
      (e (w.2.2 - w.1 • y.2) j : ℂ)
    rw [hz,hs,slope_real,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_mul,mul_comm (w.1:ℂ)]
  · change (SprayPoly.eval (SprayPoly.c Γ b d h 2) t).val (x,0) = _
    rw [SprayPoly.c_eq]
    change -Complex.I * (h:ℂ) * (d:ℂ) * (((2-1:ℝ):ℂ)*
      (SprayPoly.G Γ b (-t) SprayPoly.S).val (x,0)) = _
    rw [hs]
    norm_num

end
end OnePatch.Physical.Geometry.Contour.BoxFrame
