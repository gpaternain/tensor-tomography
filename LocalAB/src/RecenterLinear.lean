import RecenterDepth
import Mathlib.Tactic.Module

/-! A triangular change of coordinates. The shear appears only in
the transverse position, along the first coordinate. -/
namespace OnePatch.Recenter
open Boxes Metric Set
noncomputable section
set_option maxHeartbeats 800000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i p x : Coord V} {a c : ℝ}

def shear (d b r : ℝ) (u : V) : Coord V →ₗ[ℝ] Coord V where
  toFun x := (d*x.1, d*x.2.1, b • x.2.2.1 + x.1 • u,
    d • x.2.2.2.1, r*x.2.2.2.2)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,mul_add,smul_add,add_smul,Prod.mk_add_mk]
    rw [add_add_add_comm (b • x.2.2.1)]
  map_smul' t x := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_add,smul_eq_mul,RingHom.id_apply,
      Prod.smul_mk]
    rw [mul_left_comm d t,mul_left_comm d t,mul_left_comm r t,
      smul_comm d t,smul_comm b t,mul_smul]

def triangle (d e r t : ℝ) (u : V) (hd : d*e=1) (hr : r*t=1) : Coord V ≃ₗ[ℝ] Coord V where
  toLinearMap := shear d (d*d) r (-(d*d) • u)
  invFun := shear e (e*e) t (e • u)
  left_inv x := by
    have he := (mul_comm _ _).trans hd
    have ht := (mul_comm _ _).trans hr
    have hb : (e*e)*(d*d) = 1 := by linear_combination (e*d+1)*he
    simp only [shear,LinearMap.coe_mk,AddHom.coe_mk,← mul_assoc,he,ht,hb,
      one_mul,smul_smul,smul_add,one_smul]
    congr 3
    match_scalars <;> ring_nf
    linear_combination -(e*x.1*d)*he
  right_inv x := by
    have hb : (d*d)*(e*e) = 1 := by linear_combination (d*e+1)*hd
    simp only [shear,LinearMap.coe_mk,AddHom.coe_mk,← mul_assoc,hd,hr,hb,
      one_mul,smul_smul,smul_add,one_smul]
    congr 3
    module

theorem norm_shear {d b r : ℝ} {u : V}
    (hd : |d| ≤ 2) (hb : |b| ≤ 4) (hr : |r| ≤ 2) (hu : ‖u‖ ≤ 4)
    (x : Coord V) : ‖shear d b r u x‖ ≤ 8 * ‖x‖ := by
  have hx : ‖x‖ ≤ ‖x‖ := le_rfl
  simp only [Prod.norm_def,max_le_iff] at hx
  obtain ⟨hx₁,hx₂,hx₃,hx₄,hx₅⟩ := hx
  change ‖(d*x.1, d*x.2.1, b • x.2.2.1 + x.1 • u,
    d • x.2.2.2.1, r*x.2.2.2.2)‖ ≤ _
  simp only [Prod.norm_def,max_le_iff,norm_mul,norm_smul]
  rw [← Real.norm_eq_abs] at hd hb hr
  have hm : 2*‖x‖ ≤ 8*‖x‖ := by linarith only [norm_nonneg x]
  refine ⟨(mul_le_mul hd hx₁ (norm_nonneg _) (by norm_num)).trans hm,
    (mul_le_mul hd hx₂ (norm_nonneg _) (by norm_num)).trans hm,?_,
    (mul_le_mul hd hx₄ (norm_nonneg _) (by norm_num)).trans hm,
    (mul_le_mul hr hx₅ (norm_nonneg _) (by norm_num)).trans hm⟩
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  exact (add_le_add (mul_le_mul hb hx₃ (norm_nonneg _) (by norm_num))
    (mul_le_mul hx₁ hu (norm_nonneg _) (norm_nonneg x))).trans_eq (by ring)


theorem lip_linear (T : Coord V →ₗ[ℝ] Coord V)
    (h : ∀ x, ‖T x‖ ≤ 8 * ‖x‖) : LipschitzWith 8 T := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  simpa only [NNReal.coe_ofNat] using h (x-y)

end
end OnePatch.Recenter
