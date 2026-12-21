import ActualTest

namespace OnePatch.Physical.Geometry.Contour
open Recenter Boxes Topology Concrete Filter Set Metric MeasureTheory
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

variable {V Y X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    [TopologicalSpace X] {D : Set ℂ} {r a c : ℝ}

def affineSlope (q : CSite V) (u : V) (z : ℂ) : CSite V :=
  (q.1,q.2.1 + z.re • u,q.2.2 + z.im • u)

theorem affine_lines (L : (ℝ × V) →L[ℝ] Y) (q : X → CSite V) (u : V)
    (hq : Continuous q)
    (hi : ∀ z ∈ D, ∀ x, affineSlope (q x) u z ∈ ball 0 (r/2)) :
    Lines D r L (fun p => affineSlope (q p.2) u p.1) := by
  refine ⟨by unfold affineSlope; fun_prop,hi,fun _ _ _ => rfl,?_,?_⟩
  · intro z _ x
    have eq : (fun w => liftedSlope L (affineSlope (q x) u w)) =
        fun w : ℂ => liftedSlope L (q x) + w • L (0,u) := by
      funext w
      unfold liftedSlope affineSlope
      dsimp only
      rw [show ((1,(q x).2.1 + w.re • u) : ℝ × V) =
          (1,(q x).2.1) + w.re • ((0,u) : ℝ × V) by simp,
        show ((0,(q x).2.2 + w.im • u) : ℝ × V) =
          (0,(q x).2.2) + w.im • ((0,u) : ℝ × V) by simp,
        map_add,map_add,map_smul,map_smul,smul_add]
      conv_rhs => rw [← Complex.re_add_im w,add_smul]
      have hcoe (s : ℝ) (v : Y) : (s : ℂ) • v = s • v := by
        rw [show (s : ℂ) = s • (1 : ℂ) by simp [Complex.real_smul],smul_assoc,one_smul]
      rw [mul_comm _ Complex.I,mul_smul,hcoe,hcoe]
      abel
    change DifferentiableAt ℂ (fun w => liftedSlope L (affineSlope (q x) u w)) z
    rw [eq]
    exact (differentiableAt_id.smul_const _).const_add _
  let A := Complex.reCLM.smulRight ((0,u,0) : CSite V) +
    Complex.imCLM.smulRight ((0,0,u) : CSite V)
  refine ⟨fun _ => A 1,continuousOn_const,?_⟩
  intro z _ x
  have eq : (fun w => affineSlope (q x) u w) = fun w => q x + A w := by
    funext w
    simp [affineSlope,A]
    exact Prod.ext (by simp) (Prod.ext rfl rfl)
  have hd : HasFDerivAt (fun w => affineSlope (q x) u w) A z := by
    rw [eq]
    exact A.hasFDerivAt.const_add _
  exact ⟨hd.differentiableAt.hasFDerivAt,DFunLike.congr_fun hd.fderiv _⟩

def verticalShift (u : V) (z : ℂ) (x : Phase V) : Phase V :=
  (x.1 + shift 0 (z.re • u),x.2 + z.im • u)

theorem vertical_place (i : Index V a) (u : V) (z : ℂ) (x : Phase V) :
    complexPlace i (verticalShift u z x) =
      affineSlope (complexPlace i x) (depth a i.val • u) z := by
  simp only [complexPlace,affineSlope,verticalShift,spatial,place,shift,
    Prod.fst_add,Prod.snd_add,add_zero,smul_add,add_assoc]
  rw [smul_comm (depth a i.val) z.re,smul_comm (depth a i.val) z.im]

theorem placed_lines (i : Index V a) (ha : a ≤ 1/100) (hc : c ≤ 1/200)
    (hr : 0 < r) (h : 2*a < (r/4)^2)
    (L : (ℝ × V) →L[ℝ] Y) (q : X → Phase V) (u : V) (hq : Continuous q)
    (hin : ∀ z ∈ D, ∀ x, verticalShift u z (q x) ∈ omega V c c 8) :
    Lines D r L (fun p => complexPlace i (verticalShift u p.1 (q p.2))) := by
  simp_rw [vertical_place]
  apply affine_lines L (fun x => complexPlace i (q x)) _
    ((complexPlace_smooth i).continuous.comp hq)
  intro z hz x
  rw [← vertical_place]
  exact complexPlace_inside i ha hc hr h (hin z hz x)

end
end OnePatch.Physical.Geometry.Contour
