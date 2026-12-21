import Boxes

/-! Real rescaling of a centre. Both physical points and rescaled
coordinates are ordered as (s,y,z,u,frequency). -/
namespace OnePatch.Recenter
open Boxes Metric Set
noncomputable section
set_option maxHeartbeats 800000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i p x : Coord V} {a c : ℝ}

omit [NormedSpace ℝ V] in
def depth (a : ℝ) (i : Coord V) :=
  a - i.1 - i.2.1^2 - ‖i.2.2.1‖^2 - ‖i.2.2.2.1‖^2

structure Admissible (a : ℝ) (i : Coord V) : Prop where
  pos : 0 < depth a i
  start : -(depth a i)/4 ≤ i.1
  freq : 4 ≤ i.2.2.2.2

def place (a : ℝ) (i x : Coord V) : Coord V :=
  (i.1 + depth a i*x.1, i.2.1 + depth a i*x.2.1,
   i.2.2.1 + depth a i • (x.1 • i.2.2.2.1 + depth a i • x.2.2.1),
   i.2.2.2.1 + depth a i • x.2.2.2.1, i.2.2.2.2*x.2.2.2.2)

theorem norm_sq_move {E : Type*} [NormedAddCommGroup E] {u v : E} {d : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hu : ‖u‖ ≤ 1/4) (hv : ‖v‖ ≤ d/10) :
    |‖u+v‖^2 - ‖u‖^2| ≤ 3*d/50 := by
  have hs : ‖u+v‖ + ‖u‖ ≤ 3/5 := by
    linarith only [norm_add_le u v,hu,hv,hd']
  have h : |‖u+v‖ - ‖u‖| ≤ d/10 := by
    exact (abs_norm_sub_norm_le (u+v) u).trans (by rwa [add_sub_cancel_left])
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hb := mul_le_mul h hs (add_nonneg (norm_nonneg _) (norm_nonneg _)) (show 0 ≤ d/10 by positivity)
  linarith only [hb]

omit [NormedSpace ℝ V] in
theorem small_centre (ha : a ≤ 1/100) (hi : Admissible a i) :
    depth a i ≤ 1 ∧ |i.2.1| ≤ 1/4 ∧ ‖i.2.2.1‖ ≤ 1/4 ∧ ‖i.2.2.2.1‖ ≤ 1/4 := by
  have e : depth a i = a - i.1 - i.2.1^2 - ‖i.2.2.1‖^2 - ‖i.2.2.2.1‖^2 := rfl
  have hy := sq_nonneg i.2.1
  have hz := sq_nonneg ‖i.2.2.1‖
  have hu := sq_nonneg ‖i.2.2.2.1‖
  refine ⟨by linarith only [hi.start,e,ha,hy,hz,hu],?_,?_,?_⟩ <;>
    apply le_of_sq_le_sq _ (by norm_num) <;>
    try simp only [sq_abs]
  all_goals linarith only [hi.start,hi.pos,e,ha,hy,hz,hu]

theorem depth_compare (ha : a ≤ 1/100) (hc : c ≤ 1/100) (hi : Admissible a i)
    (hp : p ∈ Q V (6*c)) :
    depth a i / 2 ≤ depth a (place a i p) ∧ depth a (place a i p) ≤ 2 * depth a i := by
  let d := depth a i
  have hd : 0 ≤ d := hi.pos.le
  obtain ⟨hd',hy,hz,hu⟩ := small_centre ha hi
  obtain ⟨hs',hy',hz',hu',_⟩ := (mem_Q p _).mp hp
  have hs : |d*p.1| ≤ d/10 := by
    rw [abs_mul,abs_of_nonneg hd]
    linarith only [mul_le_mul_of_nonneg_left (show |p.1| ≤ 1/10 by linarith only [hs',hc]) hd]
  have ey := norm_sq_move hd hd' (u := i.2.1) (v := d*p.2.1) (by rwa [Real.norm_eq_abs])
    (by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hd]
      linarith only [mul_le_mul_of_nonneg_left (show |p.2.1| ≤ 1/10 by linarith only [hy',hc]) hd])
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs] at ey
  have eu := norm_sq_move hd hd' hu (v := d • p.2.2.2.1) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hd]
    linarith only [mul_le_mul_of_nonneg_left (show ‖p.2.2.2.1‖ ≤ 1/10 by linarith only [hu',hc]) hd])
  have z : ‖p.1 • i.2.2.2.1 + d • p.2.2.1‖ ≤ 1/10 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hd]
    have h₁ := mul_le_mul_of_nonneg_left hu (abs_nonneg p.1)
    have h₂ := mul_le_of_le_one_left (norm_nonneg p.2.2.1) hd'
    dsimp only [d] at *
    linarith only [hs',hz',hc,h₁,h₂]
  have ez := norm_sq_move hd hd' hz (v := d • (p.1 • i.2.2.2.1 + d • p.2.2.1)) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hd]
    linarith only [mul_le_mul_of_nonneg_left z hd])
  have he : d = a - i.1 - i.2.1^2 - ‖i.2.2.1‖^2 - ‖i.2.2.2.1‖^2 := rfl
  have he' : depth a (place a i p) =
      a - (i.1+d*p.1) - (i.2.1+d*p.2.1)^2 -
        ‖i.2.2.1 + d • (p.1 • i.2.2.2.1 + d • p.2.2.1)‖^2 -
        ‖i.2.2.2.1 + d • p.2.2.2.1‖^2 := rfl
  change d/2 ≤ _ ∧ _ ≤ 2*d
  constructor <;> linarith only [hd,he,he',abs_le.mp hs,abs_le.mp ey,abs_le.mp ez,abs_le.mp eu]

end
end OnePatch.Recenter
