import PhaseRational

/-! The derivatives of the axial phase are determined locally.
The formula below applies to the real part of complex expressions,
so no separate reality hypotheses are needed for this step. -/
namespace OnePatch.Physical.Geometry
open Concrete Set MeasureTheory Complex
open scoped ComplexConjugate ContDiff
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω : Set X} {f g v r S : Coef X}

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

def reCoef (f : Coef X) := (1/2:ℂ) • (f + Normal.conjugate f)

theorem reCoef_val (f : Coef X) (x : X) : (reCoef f).val x = (f.val x).re := by
  change (1/2:ℂ) * (f.val x + conj (f.val x)) = _
  rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

theorem dc_reCoef (t : X) (f : Coef X) : dc t (reCoef f) = reCoef (dc t f) := by
  unfold reCoef
  rw [map_smul,map_add]
  rw [show dc t (Normal.conjugate f) = Normal.conjugate (dc t f) from
    Subtype.ext (funext (fun x => dc_conjugate t x f))]

theorem dc_pow_val (t x : X) (f : Coef X) (k : ℕ) :
    (dc t (f^(k+1))).val x = ((k:ℂ)+1) * f.val x ^ k * (dc t f).val x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, dc_product]
    change (dc t (f^(k+1))).val x * f.val x + f.val x^(k+1) * (dc t f).val x = _
    rw [ih]
    push_cast
    ring

variable {s : Form X ι} {φ : Coef X}

structure AxialInput (s : Form X ι) (Ω : Set X) (S φ : Coef X) : Prop where
  cell : IsOpen Ω
  sslope : dc s.S S = 1
  t : dc s.T S = 0
  cross : dc s.S s.r = 0
  identity : ∀ x ∈ Ω, φ.val x = ((s.r.val x ^ 2 / (1-S.val x)^4).re:ℂ)

namespace AxialInput
variable (p : AxialInput s Ω S φ) (hv : Reciprocal Ω (1-S) v)
include p hv

theorem sv {x : X} (hx : x ∈ Ω) : (dc s.S v).val x = v.val x ^ 2 := by
  have hh := hv.deriv p.cell s.S hx
  rw [map_sub,dc_one,p.sslope] at hh
  change (dc s.S v).val x = -(v.val x^2 * (0-1)) at hh
  simpa using hh

theorem tv {x : X} (hx : x ∈ Ω) : (dc s.T v).val x = 0 := by
  have hh := hv.deriv p.cell s.T hx
  rw [map_sub,dc_one,p.t,sub_self,mul_zero,neg_zero] at hh
  exact hh

theorem coeff : EqOn φ.val (reCoef (s.r^2*v^4)).val Ω := by
  intro x hx
  rw [p.identity x hx, reCoef_val]
  change _ = ((s.r.val x^2*v.val x^4).re:ℂ)
  rw [hv.value hx,inv_pow,div_eq_mul_inv]
  rfl

theorem fs : EqOn (dc s.S φ).val (reCoef ((4:ℂ) • (s.r^2*v^5))).val Ω := by
  intro x hx
  have he := cell_deriv (t := s.S) p.cell (p.coeff hv) hx
  rw [dc_reCoef, dc_product] at he
  rw [he,reCoef_val,reCoef_val]
  change (((dc s.S (s.r^(1+1))).val x * v.val x^4 +
    s.r.val x^2 * (dc s.S (v^(3+1))).val x).re:ℂ) =
    ((4 * (s.r.val x^2 * v.val x^5)).re:ℂ)
  rw [dc_pow_val,dc_pow_val,p.cross,p.sv hv hx]
  congr 2
  change _ * 0 * _ + _ = _
  norm_num
  ring

theorem fr : EqOn (dc s.T φ).val (reCoef ((2:ℂ) • (s.r*v^4))).val Ω := by
  intro x hx
  have he := cell_deriv (t := s.T) p.cell (p.coeff hv) hx
  rw [dc_reCoef, dc_product] at he
  rw [he,reCoef_val,reCoef_val]
  change (((dc s.T (s.r^(1+1))).val x * v.val x^4 +
    s.r.val x^2 * (dc s.T (v^(3+1))).val x).re:ℂ) =
    ((2 * (s.r.val x * v.val x^4)).re:ℂ)
  rw [dc_pow_val,dc_pow_val,s.radial,p.tv hv hx]
  congr 2
  change _ * 1 * _ + _ = _
  norm_num
  ring

theorem ss : EqOn (dc s.S (dc s.S φ)).val (reCoef ((20:ℂ) • (s.r^2*v^6))).val Ω := by
  intro x hx
  have he := cell_deriv (t := s.S) p.cell (p.fs hv) hx
  rw [dc_reCoef,map_smul,dc_product] at he
  rw [he,reCoef_val,reCoef_val]
  change ((4 * ((dc s.S (s.r^(1+1))).val x * v.val x^5 +
    s.r.val x^2 * (dc s.S (v^(4+1))).val x)).re:ℂ) =
    ((20 * (s.r.val x^2 * v.val x^6)).re:ℂ)
  rw [dc_pow_val,dc_pow_val,p.cross,p.sv hv hx]
  congr 2
  change 4 * (_ * 0 * _ + _) = _
  norm_num
  ring

theorem sr : EqOn (dc s.S (dc s.T φ)).val (reCoef ((8:ℂ) • (s.r*v^5))).val Ω := by
  intro x hx
  have he := cell_deriv (t := s.S) p.cell (p.fr hv) hx
  rw [dc_reCoef,map_smul,dc_product] at he
  rw [he,reCoef_val,reCoef_val]
  change ((2 * ((dc s.S s.r).val x * v.val x^4 +
    s.r.val x * (dc s.S (v^(3+1))).val x)).re:ℂ) =
    ((8 * (s.r.val x * v.val x^5)).re:ℂ)
  rw [dc_pow_val,p.cross,p.sv hv hx]
  congr 2
  change 2 * (0 * _ + _) = _
  norm_num
  ring

theorem rr : EqOn (dc s.T (dc s.T φ)).val (reCoef ((2:ℂ) • (v^4))).val Ω := by
  intro x hx
  have he := cell_deriv (t := s.T) p.cell (p.fr hv) hx
  rw [dc_reCoef,map_smul,dc_product] at he
  rw [he,reCoef_val,reCoef_val]
  change ((2 * ((dc s.T s.r).val x * v.val x^4 +
    s.r.val x * (dc s.T (v^(3+1))).val x)).re:ℂ) =
    ((2 * v.val x^4).re:ℂ)
  rw [dc_pow_val,s.radial,p.tv hv hx]
  congr 2
  change 2 * (1 * _ + _) = _
  norm_num

end AxialInput

end
end OnePatch.Physical.Geometry
