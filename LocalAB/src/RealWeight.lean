import RealDensity

/-! Central real weight on the core. The denominator stays uniformly
away from zero, independently of the depth of the selected centre. -/
namespace OnePatch.Physical.Geometry
open Recenter Boxes Set
noncomputable section
set_option maxHeartbeats 900000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i p x : Coord V} {a c : ℝ}

theorem core_depth (ha : a ≤ 1/100) (hc : c ≤ 1/20000000) (hi : Admissible a i)
    (hp : p ∈ Q V (c/100)) :
    3/4 ≤ depth a (place a i p) / depth a i ∧ depth a (place a i p) / depth a i ≤ 5/4 := by
  let d := depth a i
  have hd : 0 ≤ d := hi.pos.le
  obtain ⟨hd',hy,hz,hu⟩ := small_centre ha hi
  obtain ⟨hs',hy',hz',hu',_⟩ := (mem_Q p _).mp hp
  have hs : |d*p.1| ≤ d/20 := by
    rw [abs_mul,abs_of_nonneg hd]
    linarith only [mul_le_mul_of_nonneg_left (show |p.1| ≤ 1/20 by linarith only [hs',hc]) hd]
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
  rw [le_div_iff₀ hi.pos,div_le_iff₀ hi.pos]
  change 3/4*d ≤ _ ∧ _ ≤ 5/4*d
  constructor <;> linarith only [hd,he,he',abs_le.mp hs,abs_le.mp ey,abs_le.mp ez,abs_le.mp eu]


theorem realWeight_bounds (ha : a ≤ 1/100) (hc : c ≤ 1/20000000)
    (hi : Admissible a i) (hx : x ∈ Q V (c/100)) :
    centralReal a i x ∈ Icc (1/4:ℝ) 4 := by
  obtain ⟨hl,hu⟩ := core_depth ha hc hi hx
  have hd := (by norm_num : (0:ℝ) < 3/4).trans_le hl
  have hf := abs_lt.mp ((mem_Q x _).mp hx).2.2.2.2
  have hr : 9/10 ≤ x.2.2.2.2 := by linarith only [hf,hc]
  have hs : x.2.2.2.2 ≤ 11/10 := by linarith only [hf,hc]
  rw [centralReal,mem_Icc,le_div_iff₀ (pow_pos hd 4),div_le_iff₀ (pow_pos hd 4)]
  constructor
  · linarith only [pow_le_pow_left₀ hd.le hu 4,pow_le_pow_left₀ (by norm_num) hr 2]
  · linarith only [pow_le_pow_left₀ (by norm_num) hl 4,
      pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 9/10).trans hr) hs 2]

theorem place_continuous (a : ℝ) (i : Coord V) : Continuous (place a i) := by
  unfold place
  fun_prop

omit [NormedSpace ℝ V] in
theorem depth_continuous (a : ℝ) : Continuous (depth (V := V) a) := by
  unfold depth
  fun_prop

theorem realWeight_meas [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (a : ℝ) (i : Coord V) : Measurable (centralReal a i) := by
  have hf : Continuous (fun x : Coord V => x.2.2.2.2^2) := by fun_prop
  have hg := ((depth_continuous a).comp (place_continuous a i)).div_const (depth a i)
  exact hf.measurable.div (hg.pow 4).measurable

end
end OnePatch.Physical.Geometry
