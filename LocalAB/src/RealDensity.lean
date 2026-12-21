import Recenter

/-! The physical exponent is independent of the chosen centre.
Only the derivative normalizations change from one chart to another. -/
namespace OnePatch.Physical.Geometry
open Recenter Boxes
noncomputable section
set_option maxHeartbeats 1000000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i p x : Coord V} {a c : ℝ}

structure Signals (V : Type*) [NormedAddCommGroup V] where
  value : Coord V → ℝ
  dy : Coord V → ℝ
  dz : Coord V → ℝ
  pos : ∀ y, 0 ≤ value y ∧ 0 ≤ dy y ∧ 0 ≤ dz y
  zero : ∀ y : Coord V, y.1 < 0 → value y = 0 ∧ dy y = 0 ∧ dz y = 0

def centralReal (a : ℝ) (i x : Coord V) :=
  x.2.2.2.2^2 / (depth a (place a i x) / depth a i)^4

namespace Signals

def energy (s : Signals V) (a δ : ℝ) (i x : Coord V) : ℝ :=
  let y := place a i x
  s.value y + (depth a i / i.2.2.2.2)^2*s.dy y +
    δ^2 * (depth a i ^ 2 / i.2.2.2.2)^2*s.dz y

def density (s : Signals V) (a δ κ : ℝ) (i x : Coord V) : ℝ :=
  let y := place a i x
  Real.exp (-2*κ * y.2.2.2.2^2 / depth a y ^ 4) * s.energy a δ i x

variable (s : Signals V) (δ κ : ℝ)

theorem energy_nonneg : 0 ≤ s.energy a δ i x := by
  obtain ⟨hv,hy,hz⟩ := s.pos (place a i x)
  dsimp only [energy]
  positivity

theorem nonneg : 0 ≤ s.density a δ κ i x :=
  mul_nonneg (Real.exp_pos _).le (s.energy_nonneg δ)

theorem vanish (hn : ¬ 0 ≤ (place a i x).1) : s.density a δ κ i x = 0 := by
  obtain ⟨hv,hy,hz⟩ := s.zero _ (lt_of_not_ge hn)
  simp only [density,energy,hv,hy,hz,mul_zero,add_zero]

theorem factor (hi : Admissible a i) (x : Coord V) :
    s.density a δ κ i x = Real.exp (-2*(κ*i.2.2.2.2^2 / depth a i ^4) *
      centralReal a i x) * s.energy a δ i x := by
  dsimp only [density,centralReal]
  congr 2
  change -2*κ * (i.2.2.2.2 * x.2.2.2.2)^2 / (depth a (place a i x))^4 = _
  rw [div_pow,div_div_eq_mul_div,← mul_div_assoc,← mul_div_assoc]
  congr 1
  field_simp [hi.pos.ne']
  ring

theorem factors (d : Ready a i p c) :
    (depth a i / i.2.2.2.2)^2 ≤ 64 * (depth a (place a i p) / (place a i p).2.2.2.2)^2 ∧
    (depth a i ^ 2 / i.2.2.2.2)^2 ≤ 64 * (depth a (place a i p)^2 / (place a i p).2.2.2.2)^2 := by
  have hr : 0 < i.2.2.2.2 := by linarith only [d.hr]
  have hb := d.hi.pos
  have hp := d.pos
  have ht (u v : ℝ) (hu : 0 ≤ u) (hv : u ≤ 4*v) :
      (u / i.2.2.2.2)^2 ≤ 64 * (v / (place a i p).2.2.2.2)^2 := by
    have he : u / i.2.2.2.2 ≤ 8 * (v / (i.2.2.2.2*p.2.2.2.2)) := by
      rw [← mul_div_assoc,← div_div,le_div_iff₀ d.fp,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (by linarith only [mul_le_mul_of_nonneg_left d.freq.2 hu,hv]) hr.le
    exact (pow_le_pow_left₀ (div_nonneg hu hr.le) he 2).trans_eq (by
      rw [mul_pow]
      norm_num [place])
  refine ⟨ht _ _ hb.le (by linarith only [d.depths.1,hp]),ht _ _ (sq_nonneg _) ?_⟩
  linarith only [pow_le_pow_left₀ (half_pos hb).le d.depths.1 2]

theorem compare (d : Ready a i p c) (x : Coord V) :
    s.density a δ κ i x ≤ 64 * s.density a δ κ (place a i p) (change a i p x) := by
  obtain ⟨hv,hy,hz⟩ := s.pos (place a i x)
  obtain ⟨h₁,h₂⟩ := factors d
  dsimp only [density,energy]
  rw [d.exact_place x,mul_left_comm 64]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  linarith only [hv,mul_le_mul_of_nonneg_right h₁ hy,
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg (sq_nonneg δ) hz)]

end Signals
end
end OnePatch.Physical.Geometry
