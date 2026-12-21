import ActualTest
import CircleLinear

/-! The base variables act on the scaled position with factors d and d².
The real frequency and the imaginary slope are unchanged. -/
namespace OnePatch.Physical.Geometry.Contour
open Recenter Boxes Topology Laurent Laurent.Circle Concrete Filter Set Metric MeasureTheory Reflected
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V Y X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    [TopologicalSpace X] {D : Set ℂ}
    {T ρ r a c : ℝ} {F : Space V → ℝ × V → ℂ}
    {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {L : (ℝ × V) →L[ℝ] Y} {W : Space V × Y → ℂ}
    {U : CSite V → ℝ →ᵇ ℂ}


def baseAxis (y : ℝ) (b : V) : Phase V :=
  ((0,y,b,0,0),0)

def scaledAxis (i : Index V a) (y : ℝ) (b : V) : CSite V :=
  ((0,depth a i.val * y,depth a i.val • (depth a i.val • b)),0,0)

theorem baseAxis_place (i : Index V a) (y : ℝ) (b : V) (x : Phase V) (t : ℝ) :
    complexPlace i (x + t • baseAxis y b) =
      complexPlace i x + t • scaledAxis i y b := by
  simp [complexPlace,spatial,place,baseAxis,scaledAxis,mul_add,smul_add,add_assoc]
  rw [smul_comm (depth a i.val) t,smul_comm (depth a i.val) t]
  constructor <;> ring

theorem scaledAxis_norm (i : Index V a) (ha : a ≤ 1/100) (y : ℝ) (b : V) :
    ‖scaledAxis i y b‖ ≤ max |y| ‖b‖ := by
  have hd := (small_centre ha i.property).1
  have h : 0 ≤ max |y| ‖b‖ := le_trans (abs_nonneg _) (le_max_left _ _)
  simp only [scaledAxis,Prod.norm_def,max_le_iff,norm_zero,norm_smul,Real.norm_eq_abs,
    abs_mul,abs_of_pos i.property.pos]
  exact ⟨⟨h,(mul_le_of_le_one_left (abs_nonneg y) hd).trans (le_max_left _ _),
    (mul_le_of_le_one_left (mul_nonneg i.property.pos.le (norm_nonneg b)) hd).trans
      ((mul_le_of_le_one_left (norm_nonneg b) hd).trans (le_max_right _ _))⟩,h,h⟩

theorem baseAxis_derivative (ht : 0 < T) (hu : ContDiff ℝ ∞ U)
    (i : Index V a) {k : Phase V → ℂ} {x : Phase V}
    (he : k =ᶠ[𝓝 x] unbuffered T U i) (y : ℝ) (b : V) :
    partialD (baseAxis y b) k x =
      unbuffered T (fun p => fderiv ℝ U p (scaledAxis i y b)) i x := by
  let q := complexPlace i x
  let η := (place a i.val x.1).2.2.2.2
  let f : CSite V → ℂ := fun p => integral (T/2) (U p) η
  have eq : (fun t : ℝ => unbuffered T U i (x + t • baseAxis y b)) =
      fun t => f (q + t • scaledAxis i y b) := by
    funext t
    unfold unbuffered
    rw [baseAxis_place]
    have hη : (place a i.val (x + t • baseAxis y b).1).2.2.2.2 = η := by
      simp [η,place,baseAxis]
    rw [hη]
    rfl
  have h : lineDeriv ℝ (unbuffered T U i) x (baseAxis y b) =
      lineDeriv ℝ f q (scaledAxis i y b) := by unfold lineDeriv; rw [eq]
  have hf : DifferentiableAt ℝ f q :=
    differentiable_transform (half_pos ht) η (hu.differentiable (by simp) q)
  rw [((unbuffered_smooth ht hu i).differentiable (by simp) x).lineDeriv_eq_fderiv,
    hf.lineDeriv_eq_fderiv] at h
  rw [partialD,he.fderiv_eq,h]
  exact dx_transform (half_pos ht) η (hu.differentiable (by simp) q) _

end
end OnePatch.Physical.Geometry.Contour
