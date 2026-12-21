import RChartSpray
import RCellHorizontal

/-! The sum of the scaled horizontal and slope vectors is the
projective field, with the common depth factor. -/
namespace OnePatch.Physical.Geometry.Contour.BoxFrame
open Boxes Concrete Set Metric MeasureTheory Filter Topology Recenter
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 190000

variable {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {a : ℝ}
    [Fintype ι] [DecidableEq ι] {E : ι → V} {e : V →ₗ[ℝ] (ι → ℝ)}

def site (i : Index V a) (v : Phase V) : Site V := ((siteAxis i v).1,(siteAxis i v).2.1)

theorem z_vector (i : Index V a) (z : V) :
    site i (baseAxis 0 z) = ((0,0,depth a i.val • (depth a i.val • z)),0) := by
  simp [site,siteAxis,baseAxis]

theorem u_vector (i : Index V a) (z : V) :
    site i (Boxes.slope z) = (0,depth a i.val • z) := by
  simp [site,siteAxis,Boxes.slope,Boxes.shift]

theorem z_sum (o : Ortho E e) (i : Index V a) (z : V) :
    ∑ j, e z j • site i (baseAxis 0 (E j)) = site i (baseAxis 0 z) := by
  let L : V →L[ℝ] Site V := (ContinuousLinearMap.inl ℝ (Space V) V).comp
    ((ContinuousLinearMap.inr ℝ ℝ (ℝ × V)).comp (ContinuousLinearMap.inr ℝ ℝ V))
  let G := (depth a i.val) • (depth a i.val • L)
  have he (v : V) : site i (baseAxis 0 v) = G v := by
    rw [z_vector]
    change _ = depth a i.val • (depth a i.val • (((0,0,v),0) : Site V))
    simp
  simp_rw [he,← map_smul,← map_sum,o.span]

theorem u_sum (o : Ortho E e) (i : Index V a) (z : V) :
    ∑ j, e z j • site i (Boxes.slope (E j)) = site i (Boxes.slope z) := by
  let G := depth a i.val • (ContinuousLinearMap.inr ℝ (Space V) V)
  have he (v : V) : site i (Boxes.slope v) = G v := by
    rw [u_vector]
    change _ = depth a i.val • ((0,v) : Site V)
    simp
  simp_rw [he,← map_smul,← map_sum,o.span]

theorem projective_vector (o : Ortho E e) (i : Index V a) (x : Coord V)
    (t : ℝ) (w : Space V) :
    let y := spatial (place a i.val x)
    let p := projectiveField (y,t) w
    site i (start V) + t • site i (baseAxis 1 0) +
      (∑ j, e x.2.2.2.1 j • site i (baseAxis 0 (E j))) +
      (∑ j, e p.1.2 j • site i (Boxes.slope (E j))) =
      depth a i.val • p.1 := by
  intro y p
  rw [z_sum o,u_sum o,z_vector,u_vector]
  have hs : site i (start V) =
      ((depth a i.val,0,depth a i.val • i.val.2.2.2.1),0) := by simp [site,siteAxis,start]
  have hy : site i (baseAxis 1 (0:V)) = ((0,depth a i.val,0),0) := by
    simp [site,siteAxis,baseAxis]
  rw [hs,hy]
  change _ = depth a i.val • (((1,t,i.val.2.2.2.1 + depth a i.val • x.2.2.2.1),p.1.2) : Site V)
  simp [smul_add,mul_comm]

theorem projective_sum (o : Ortho E e) (i : Index V a) (x : Coord V)
    (t : ℝ) (w : Space V) (D : Site V →L[ℝ] ℂ) :
    let y := spatial (place a i.val x)
    let p := projectiveField (y,t) w
    D (site i (start V)) + (t:ℂ) * D (site i (baseAxis 1 0)) +
      (∑ j, (e x.2.2.2.1 j : ℂ) * D (site i (baseAxis 0 (E j)))) +
      (∑ j, (e p.1.2 j : ℂ) * D (site i (Boxes.slope (E j)))) =
      (depth a i.val : ℂ) * D p.1 := by
  have he := congrArg D (projective_vector o i x t w)
  simpa only [map_add,map_sum,map_smul,Complex.real_smul] using he

end
end OnePatch.Physical.Geometry.Contour.BoxFrame
