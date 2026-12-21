import RChartAxis
import RChartCombine

/-! The rescaled real symbol agrees with the original projective
transport expression, including every depth and frequency factor. -/
namespace OnePatch.Physical.Geometry.Contour.BoxFrame
open Recenter Boxes Concrete Set Metric MeasureTheory
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 210000

variable {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Fintype ι] [DecidableEq ι] {E : ι → V} {e : V →ₗ[ℝ] (ι → ℝ)}
    {a : ℝ} {A : Acceleration V}

theorem symbol_real (o : Ortho E e) (hA : ContDiff ℝ ∞ A) (i : Index V a)
    (x : Coord V) (t : ℝ) (u w : ℂ) (D : Site V →L[ℝ] ℂ) :
    let y := spatial (place a i.val x)
    let v := diagonalAcceleration A y.1 (1,t,y.2)
    let p := projectiveField (y,t) v
    let h := (Recenter.R i)⁻¹
    let s := cellForm E e (gamma E e hA i) i h 2
    cellSymbol s i (x,0) t u w (fun b => D ((siteAxis i b).1,(siteAxis i b).2.1)) =
      -Complex.I * (h:ℂ) * (depth a i.val : ℂ) * (D p.1 + (p.2:ℂ)*w + (v.1:ℂ)*u) := by
  intro y v p h s
  let t' : Coef (Phase V) := (-(t:ℂ)) • (1 : Coef (Phase V))
  have ht : t'.val (x,0) = -(t:ℂ) := mul_one _
  obtain ⟨hq,hg,hc⟩ := real_polynomials o hA i h x t' t ht
  change (SprayPoly.eval s.q t').val (x,0) = (depth a i.val : ℂ) * (p.2:ℂ) at hq
  change ∀ j, (SprayPoly.eval (fun l => s.g (j,l)) t').val (x,0) = (e p.1.2 j : ℂ) at hg
  change (SprayPoly.eval s.c t').val (x,0) = -Complex.I * (h:ℂ) * (depth a i.val : ℂ) * (v.1:ℂ) at hc
  have hb (j : ι) : (s.b j).val (x,0) = (e x.2.2.2.1 j : ℂ) := by
    change (e x.2.2.2.1 j : ℂ) + Complex.I * (e 0 j : ℂ) = _
    simp
  rw [symbol_sum s i _ _ _ _ _ t' ht]
  simp only [hq,hg,hc,hb]
  have he :
      D (site i s.S) + (t:ℂ) * D (site i s.Y) +
      (∑ j, (e x.2.2.2.1 j : ℂ) * D (site i (s.Z j))) +
      (∑ j, (e p.1.2 j : ℂ) * D (site i (s.U j))) =
        (depth a i.val : ℂ) * D p.1 := projective_sum o i x t v D
  change -Complex.I * (h:ℂ) * (D (site i s.S) + (t:ℂ) * D (site i s.Y) +
      (∑ j, (e x.2.2.2.1 j : ℂ) * D (site i (s.Z j))) +
      (∑ j, (e p.1.2 j : ℂ) * D (site i (s.U j))) +
      (depth a i.val : ℂ) * (p.2:ℂ) * w) +
      -Complex.I * (h:ℂ) * (depth a i.val : ℂ) * (v.1:ℂ) * u = _
  rw [he]
  ring

end
end OnePatch.Physical.Geometry.Contour.BoxFrame
