import RecenterLinear

/-! Recenter the old scaled chart at p. The ratio d₀/d₁ multiplies
S,Y,U, its square multiplies the shear-corrected Z, and R/R₁
multiplies the frequency deviation. -/
namespace OnePatch.Recenter
open Boxes Metric Set
noncomputable section
set_option maxHeartbeats 800000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i p x : Coord V} {a c : ℝ}

structure Ready (a : ℝ) (i p : Coord V) (c : ℝ) : Prop where
  ha : a ≤ 1/100
  hc : c ≤ 1/100
  hi : Admissible a i
  hr : 10 ≤ i.2.2.2.2
  hp : p ∈ Q V (6*c)

def ratio (a : ℝ) (i p : Coord V) := depth a i / depth a (place a i p)

/-- Outside nonsingular coordinates use the identity. -/
def T (a : ℝ) (i p : Coord V) : Coord V ≃ₗ[ℝ] Coord V :=
  if h : ratio a i p ≠ 0 ∧ p.2.2.2.2 ≠ 0 then
    triangle (ratio a i p) (ratio a i p)⁻¹ (p.2.2.2.2)⁻¹ p.2.2.2.2
      p.2.2.2.1 (mul_inv_cancel₀ h.1) (inv_mul_cancel₀ h.2)
  else LinearEquiv.refl ℝ _

def change (a : ℝ) (i p x : Coord V) : Coord V :=
  centre V + T a i p (x-p)

namespace Ready
variable (d : Ready a i p c)
include d

theorem depths : depth a i / 2 ≤ depth a (place a i p) ∧
    depth a (place a i p) ≤ 2 * depth a i :=
  depth_compare d.ha d.hc d.hi d.hp

theorem pos : 0 < depth a (place a i p) := (half_pos d.hi.pos).trans_le d.depths.1

theorem range : 1/2 ≤ ratio a i p ∧ ratio a i p ≤ 2 := by
  rw [ratio,le_div_iff₀ d.pos,div_le_iff₀ d.pos]
  constructor <;> linarith only [d.depths.1,d.depths.2]

theorem rp : 0 < ratio a i p := div_pos d.hi.pos d.pos

omit [NormedSpace ℝ V] in
theorem freq : 1/2 ≤ p.2.2.2.2 ∧ p.2.2.2.2 ≤ 2 := by
  have h := abs_lt.mp ((mem_Q p _).mp d.hp).2.2.2.2
  constructor <;> linarith only [h,d.hc]

omit [NormedSpace ℝ V] in
theorem fp : 0 < p.2.2.2.2 := by linarith only [d.freq.1]

theorem new (hs : 0 ≤ (place a i p).1) : Admissible a (place a i p) := by
  refine ⟨d.pos,by linarith only [d.pos,hs],?_⟩
  change 4 ≤ i.2.2.2.2 * p.2.2.2.2
  linarith only [mul_le_mul d.hr d.freq.1 (by norm_num)
    (show 0 ≤ i.2.2.2.2 by linarith only [d.hr])]

theorem slope : ‖(place a i p).2.2.2.1 - i.2.2.2.1‖ / depth a i ≤ 6*c := by
  change ‖i.2.2.2.1 + depth a i • p.2.2.2.1 - i.2.2.2.1‖ / depth a i ≤ 6*c
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos d.hi.pos,
    mul_div_cancel_left₀ _ d.hi.pos.ne']
  exact ((mem_Q p _).mp d.hp).2.2.2.1.le

omit [NormedSpace ℝ V] in
theorem shear_bound : ‖p.2.2.2.1‖ ≤ 1 := by
  linarith only [((mem_Q p _).mp d.hp).2.2.2.1,d.hc]

theorem good : ratio a i p ≠ 0 ∧ p.2.2.2.2 ≠ 0 := ⟨d.rp.ne',d.fp.ne'⟩

theorem forward : LipschitzWith 8 (T a i p) := by
  rw [T,dif_pos d.good]
  have hr : |ratio a i p| ≤ 2 := (abs_of_pos d.rp).trans_le d.range.2
  have hs : |ratio a i p * ratio a i p| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul hr hr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hf : |p.2.2.2.2⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr d.fp),inv_le_iff_one_le_mul₀ d.fp]
    linarith only [d.freq.1]
  have hu : ‖-(ratio a i p * ratio a i p) • p.2.2.2.1‖ ≤ 4 := by
    rw [norm_smul,Real.norm_eq_abs,abs_neg]
    exact (mul_le_of_le_one_right (abs_nonneg _) d.shear_bound).trans hs
  exact lip_linear _ (norm_shear hr hs hf hu)

theorem backward : LipschitzWith 8 (T a i p).symm := by
  rw [T,dif_pos d.good]
  have hr : |(ratio a i p)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr d.rp),inv_le_iff_one_le_mul₀ d.rp]
    linarith only [d.range.1]
  have hs : |(ratio a i p)⁻¹ * (ratio a i p)⁻¹| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul hr hr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hf : |p.2.2.2.2| ≤ 2 := (abs_of_pos d.fp).trans_le d.freq.2
  have hu : ‖(ratio a i p)⁻¹ • p.2.2.2.1‖ ≤ 4 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) d.shear_bound).trans (hr.trans (by norm_num))
  exact lip_linear _ (norm_shear hr hs hf hu)

theorem core : MapsTo (change a i p) (ball p (c/1000)) (Q V (c/100)) := by
  intro x hx
  have h := d.forward.dist_le_mul (x-p) 0
  rw [map_zero,dist_zero_right,dist_zero_right,← dist_eq_norm,NNReal.coe_ofNat] at h
  change dist x p < c/1000 at hx
  change dist (centre V + T a i p (x-p)) (centre V) < c/100
  rw [dist_eq_norm,add_sub_cancel_left]
  linarith only [h,hx,dist_nonneg (x := x) (y := p)]

omit d in
private theorem apply_shear (i p x : Coord V) (q b r : ℝ)
    (hd : q*b = r) (hr : p.2.2.2.2 ≠ 0) :
    let put := fun (z : ℝ) (o v : Coord V) =>
      (o.1 + z*v.1, o.2.1 + z*v.2.1,
       o.2.2.1 + z • (v.1 • o.2.2.2.1 + z • v.2.2.1),
       o.2.2.2.1 + z • v.2.2.2.1, o.2.2.2.2*v.2.2.2.2)
    put q (put r i p) (centre V + shear b (b*b) p.2.2.2.2⁻¹ (-(b*b) • p.2.2.2.1) (x-p)) =
    put r i x := by
  subst r
  simp only [centre,shear,LinearMap.coe_mk,AddHom.coe_mk,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub,zero_add,Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_⟩
  · ring
  · ring
  · module
  · module
  · field_simp
    ring

theorem exact_place (x : Coord V) :
    place a (place a i p) (change a i p x) = place a i x := by
  have hd : depth a (place a i p) * ratio a i p = depth a i :=
    mul_div_cancel₀ _ d.pos.ne'
  have hr := d.fp.ne'
  rw [change,T,dif_pos d.good]
  exact apply_shear i p x _ _ _ hd hr

end Ready
end
end OnePatch.Recenter
