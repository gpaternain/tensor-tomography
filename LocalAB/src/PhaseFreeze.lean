import PhaseDeriv

/-! Uniform freezing of the model. We record an explicit coarse constant,
so the first choice of c can be made independently of the other parameters. -/
namespace OnePatch.Physical.Geometry
open Concrete Set MeasureTheory Complex
open scoped ComplexConjugate ContDiff
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω : Set X} {f g v r S : Coef X}

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {s : Form X ι} {φ : Coef X} {c ε : ℝ}

theorem power_variation {z : ℂ} (hz : ‖z‖ ≤ 2) (he : ‖z-1‖ ≤ ε) (k : ℕ) :
    ‖z^k-1‖ ≤ (2^k-1) * ε := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show z^(k+1)-1 = z*(z^k-1) + (z-1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    refine (add_le_add (mul_le_mul hz ih (norm_nonneg _) (by norm_num)) he).trans ?_
    exact le_of_eq (by ring)

theorem freeze_variation {a z w : ℂ}
    (ha : ‖a‖ ≤ 20) (hr : conj a = a)
    (hz : ‖z‖ ≤ 2) (he : ‖z-1‖ ≤ 4*c)
    (hw : ‖w‖ ≤ 2) (hf : ‖w-1‖ ≤ 4*c)
    {k n : ℕ} (hk : k ≤ 2) (hn : n ≤ 6) :
    ‖((a * (z^k * w^n)).re:ℂ) - a‖ ≤ 20400*c := by
  have hc : 0 ≤ c := by linarith only [he,norm_nonneg (z-1)]
  have hs : ‖z^k‖ ≤ 4 := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hz k).trans
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans (by norm_num))
  have ht : ‖z^k-1‖ ≤ 3 * (4*c) := by
    apply (power_variation hz he k).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk]
  have hu : ‖w^n-1‖ ≤ 63 * (4*c) := by
    apply (power_variation hw hf n).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn]
  have hl : ‖z^k*w^n - 1‖ ≤ 1020*c := by
    rw [show z^k*w^n-1 = z^k*(w^n-1) + (z^k-1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    refine (add_le_add (mul_le_mul hs hu (norm_nonneg _) (by norm_num)) ht).trans ?_
    exact le_of_eq (by ring)
  have hre : (a.re:ℂ) = a := by
    have h := Complex.add_conj a
    rw [hr,ofReal_mul,ofReal_ofNat] at h
    linear_combination -1/2*h
  rw [show ((a * (z^k * w^n)).re:ℂ) - a = ((a * (z^k*w^n-1)).re:ℂ) by
    rw [mul_sub a, mul_one, Complex.sub_re, ofReal_sub, hre]]
  rw [Complex.norm_real,Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul]
  exact (mul_le_mul ha hl (norm_nonneg _) (by norm_num)).trans (le_of_eq (by ring))

theorem AxialInput.freeze (p : AxialInput s Ω S φ) (hc : c ≤ 1/4)
    (hs : sizeOn Ω S (2*c)) (hr : nearOn Ω s.r 1 (2*c)) (hε : 20400*c ≤ ε) :
    Freeze s Ω φ ε := by
  have hlow := one_sub_lower (S := S) (Ω := Ω) (fun x hx => (hs x hx).trans (by linarith))
  obtain ⟨v,hv⟩ := reciprocal_exists hlow
  have hb (x) (hx : x ∈ Ω) {a : ℂ} (ha : ‖a‖ ≤ 20) (hreal : conj a = a)
      {k n : ℕ} (hk : k ≤ 2) (hn : n ≤ 6) :
      ‖((a * (s.r.val x ^ k * v.val x ^ n)).re:ℂ) - a‖ ≤ ε := by
    have hrx := hr x hx
    have hc' : 0 ≤ c := by linarith only [hrx,norm_nonneg (s.r.val x - 1)]
    have hz : ‖s.r.val x‖ ≤ 2 := by
      linarith only [norm_sub_norm_le (s.r.val x) 1,norm_one (α := ℂ),hrx,hc]
    have hw := hv.lower hx (hlow x hx)
    have hf : ‖v.val x - 1‖ ≤ 4*c := by
      have h : (1-S.val x)*v.val x = 1 := hv x hx
      rw [show v.val x - 1 = S.val x * v.val x by linear_combination h, norm_mul]
      exact (mul_le_mul (hs x hx) hw (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    exact (freeze_variation ha hreal hz (hrx.trans (by linarith)) hw hf hk hn).trans hε
  constructor
  · intro x hx
    rw [p.ss hv hx,reCoef_val]
    exact hb x hx (a := 20) (by norm_num) (by rw [map_ofNat]) (k := 2) (n := 6) le_rfl le_rfl
  · intro x hx
    rw [p.sr hv hx,reCoef_val]
    simpa only [pow_one] using hb x hx (a := 8) (by norm_num) (by rw [map_ofNat])
      (k := 1) (n := 5) (by decide) (by decide)
  · intro x hx
    rw [p.rr hv hx,reCoef_val]
    simpa only [pow_zero,one_mul] using hb x hx (a := 2) (by norm_num) (by rw [map_ofNat])
      (k := 0) (n := 4) (by decide) (by decide)
  · intro x hx
    rw [p.fs hv hx,reCoef_val]
    exact hb x hx (a := 4) (by norm_num) (by rw [map_ofNat]) (k := 2) (n := 5) le_rfl (by decide)
  · intro x hx
    rw [p.fr hv hx,reCoef_val]
    simpa only [pow_one] using hb x hx (a := 2) (by norm_num) (by rw [map_ofNat])
      (k := 1) (n := 4) (by decide) (by decide)

end
end OnePatch.Physical.Geometry
