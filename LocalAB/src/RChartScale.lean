import JetLineReal
import FrameSpray

/-! The affine map used for the Christoffel jet estimates is the spatial
part of the very same scaled chart used for the contour line tests. -/
namespace OnePatch.Physical.Geometry.Contour.NormalTail
open Recenter Boxes Topology Laurent Laurent.Circle Concrete Filter Set Metric MeasureTheory Reflected
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 180000

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a c σ : ℝ}
    {s : Form (Phase V) ι} {β : ι → Phase V}

def origin (i : Index V a) : Space V := (i.val.1,i.val.2.1,i.val.2.2.1)

def linear (i : Index V a) : Phase V →L[ℝ] Space V where
  toFun x := (depth a i.val*x.1.1,depth a i.val*x.1.2.1,
    depth a i.val • (x.1.1 • i.val.2.2.2.1 + depth a i.val • x.1.2.2.1))
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,mul_add,add_smul,smul_add,Prod.mk_add_mk]
    congr 2
    abel
  map_smul' t x := by
    simp only [Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,smul_eq_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp; ring
    · dsimp; ring
    · dsimp; module
  cont := by fun_prop

theorem complex_place (i : Index V a) (x : Phase V) :
    origin i + linear i x = (complexPlace i x).1 := rfl

omit [NormedSpace ℝ V] in
theorem depth_upper (i : Index V a) : depth a i.val ≤ 4*a/3 := by
  have e := i.property.start
  unfold depth at e ⊢
  linarith only [e,sq_nonneg i.val.2.1,sq_nonneg ‖i.val.2.2.1‖,sq_nonneg ‖i.val.2.2.2.1‖]

theorem linear_bound (ha : a ≤ 1/100) (h : 2*a < σ^2) (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (i : Index V a) {v : Phase V} (hv : ‖v‖ ≤ 1) : ‖linear i v‖ ≤ σ := by
  obtain ⟨hd,_,_,hu⟩ := small_centre ha i.property
  have hp := i.property.pos
  have ht : depth a i.val ≤ 2*σ/3 := by nlinarith only [h,depth_upper i,hσ,hσ']
  have hd' : depth a i.val ≤ σ := by linarith
  simp only [Prod.norm_def,max_le_iff] at hv
  have h₁ : ‖v.1.1 • i.val.2.2.2.1‖ ≤ 1/4 := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hv.1.1).trans hu
  have h₂ : ‖depth a i.val • v.1.2.2.1‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    exact (mul_le_of_le_one_left (norm_nonneg _) hd).trans hv.1.2.2.1
  change ‖(depth a i.val*v.1.1,depth a i.val*v.1.2.1,
    depth a i.val • (v.1.1 • i.val.2.2.2.1 + depth a i.val • v.1.2.2.1))‖ ≤ σ
  simp only [Prod.norm_def,max_le_iff,norm_mul,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
  simp only [Real.norm_eq_abs] at hv
  refine ⟨(mul_le_of_le_one_right hp.le hv.1.1).trans hd',
    (mul_le_of_le_one_right hp.le hv.1.2.1).trans hd',?_⟩
  have b := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  exact (mul_le_mul_of_nonneg_left b hp.le).trans (by linarith)

theorem scale {D : Set (Phase V)} (bounded : ∀ v ∈ D, ‖v‖ ≤ 1)
    (ha : a ≤ 1/100) (hc : c ≤ 1/200) (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (h : 2*a < σ^2) (i : Index V a) :
    Pullback.Scale (omega V c c 8) D (origin i) (linear i) 1 σ := by
  refine ⟨le_rfl,hσ.le,hσ',?_,?_⟩
  · intro x hx
    have hc' : 0 < c := by
      have hb : ‖x.2‖ < 8*c := mem_ball_zero_iff.mp hx.2
      linarith [norm_nonneg x.2]
    have hm : x.1 ∈ Q V (6*(2*c)) :=
      ball_subset_ball (show 8*c ≤ 6*(2*c) by linarith) hx.1
    have hw := placed_small ha (by linarith : 2*c ≤ 1/100) hσ h i hm
    rw [one_mul,complex_place]
    exact (norm_fst_le (spatial (place a i.val x.1))).trans (mem_ball_zero_iff.mp hw).le
  · intro v hv
    rw [one_mul]
    exact linear_bound ha h hσ hσ' i (bounded v hv)

theorem full_bound {E : ι → V} (hS : s.S = ((1,0,0,0,0),0))
    (hT : s.T = Boxes.radial V) (hY : s.Y = baseAxis 1 (0:V))
    (hZ : ∀ j, s.Z j = baseAxis 0 (E j)) (hU : ∀ j, s.U j = Boxes.slope (E j))
    (hβ : ∀ j, β j = (0,E j)) (hE : ∀ j, ‖E j‖ ≤ 1) :
    ∀ v ∈ full s β, ‖v‖ ≤ 1 := by
  rintro v (hv | ⟨j,rfl⟩)
  · rcases hv with rfl | rfl | rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩
    all_goals simp [hS,hT,hY,hZ,hU,baseAxis,Boxes.radial,Boxes.slope,Boxes.shift,
      Prod.norm_def,max_le_iff,hE]
  · simp [hβ,Prod.norm_def,max_le_iff,hE]

end
end OnePatch.Physical.Geometry.Contour.NormalTail
