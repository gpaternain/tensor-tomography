import PhysicalResidual

/-!
All radial orders. The half-disc comparison has the sharper factor two
by completing one square. This suffices for every order at least two,
and using radius h/2 gives the requested estimate also at order one.
-/
namespace OnePatch.Concrete
open Set MeasureTheory Curvature Cutoff Residual Metric
noncomputable section

variable {H E R : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CommRing R] [Algebra ℂ R]
  {M : R →ₐ[ℂ] Module.End ℂ E} {Q : Op E} {T : Diff M} {v : E}
  {h r d B : ℝ} {n : ℕ}

def RadialFactor (n : ℕ) (r d : ℝ) : ℝ :=
  (2:ℝ)^(n*(n+1)/2) * Real.exp (n*d/r)

theorem radial_nonneg (n : ℕ) (r d : ℝ) : 0 ≤ RadialFactor n r d := by
  unfold RadialFactor
  positivity

theorem radial_one_le (n : ℕ) (hr : 0 < r) (hd : 0 ≤ d) :
    1 ≤ RadialFactor n r d :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    (Real.one_le_exp_iff.mpr (by positivity))

omit [CompleteSpace H] in
theorem propagation_two {f : ℂ → H}
    (hr : 0 < r) (hh : 0 < h) (hd : 0 ≤ d) (hb : 0 ≤ B)
    (hol : DifferentiableOn ℂ f (closedBall 0 r))
    (diam : ∀ z ∈ closedBall (0:ℂ) r, z.im = 0 → ‖f z‖ ≤ B)
    (big : ∀ z ∈ closedBall (0:ℂ) r, ‖f z‖ ≤ B * Real.exp (d / h))
    {z : ℂ} (hz : z ∈ closedBall (0:ℂ) r) :
    ‖f z‖ ≤ B * Real.exp ((2*d/r)*(‖z‖/h)) := by
  have hz' : ‖z‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hz
  obtain ⟨a,ha,hz₀⟩ : ∃ a : ℝ, a^2 = 1 ∧ 0 ≤ a * z.im := by
    rcases le_total 0 z.im with ha|ha
    · exact ⟨1, by norm_num, by simpa⟩
    · exact ⟨-1, by norm_num, by simpa⟩
  let D := d / h / r^2
  have hD : 0 ≤ D := by unfold D; positivity
  have hbig : ∀ z ∈ closedBall (0:ℂ) r, ‖f z‖ ≤ B * Real.exp (D * r^2) := by
    simpa only [D,div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')] using big
  apply (Strip.half a ha hD hb hol diam hbig (z:=z) ⟨hz,hz₀⟩).trans
  apply mul_le_mul_of_nonneg_left _ hb
  rw [Real.exp_le_exp, Strip.real_part]
  have hid : ‖z‖^2 = z.re^2 + z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; ring
  have hs : (a*z.im)^2 = z.im^2 := by rw [mul_pow,ha,one_mul]
  have hi : a * z.im ≤ ‖z‖ := by nlinarith [sq_nonneg z.re,norm_nonneg z]
  calc
    _ ≤ D * (2 * r * ‖z‖) := by
      apply mul_le_mul_of_nonneg_left _ hD
      linarith only [hid, hs, sq_nonneg (‖z‖ - a*z.im),sq_nonneg (a*z.im),
        mul_nonneg (sub_nonneg.mpr hz') (sub_nonneg.mpr hi)]
    _ = _ := by unfold D; field_simp; ring

theorem all_controls (w : Window H Q T v n h r d B) (hh : 0 < h) (hs : h ≤ r)
    (hd : 0 ≤ d) (hb : 0 ≤ B) :
    Control Q T h v n (RadialFactor n r d * B) := by
  intro i hi
  rw [w.identification i hi]
  have hr := hh.trans_le hs
  have hh' : 0 < h/2 := by positivity
  have hs' := (half_le_self hh.le).trans hs
  have ha {z : ℂ} (hz : z ∈ closedBall (0:ℂ) r) :=
    propagation_two hr hh hd hb w.hol w.real_bound w.complex_bound hz
  have he : (2:ℝ)^(i*(i+1)/2) ≤ 2^(n*(n+1)/2) :=
    pow_le_pow_right₀ (by norm_num)
      (Nat.div_le_div_right (Nat.mul_le_mul hi (Nat.succ_le_succ hi)))
  cases i with
  | zero =>
    rw [pow_zero,one_mul,iteratedDeriv_zero]
    exact (w.real_bound 0 (mem_closedBall_self hr.le) rfl).trans
      (le_mul_of_one_le_left hb (radial_one_le n hr hd))
  | succ i =>
    cases i with
    | zero =>
      have h1 : ∀ z ∈ sphere (0:ℂ) (h/2), ‖w.f z‖ ≤ B * Real.exp (d/r) := by
        intro z hz
        have h₂ := ha (closedBall_subset_closedBall hs' (sphere_subset_closedBall hz))
        rw [mem_sphere, dist_zero_right] at hz
        rwa [hz,show 2*d/r*(h/2/h) = d/r by field_simp; ring] at h₂
      have h₁ := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hh'
        (w.hol.diffContOnCl_ball (closedBall_subset_closedBall hs')) h1
      have hf : Real.exp (d/r) ≤ Real.exp (n*d/r) := by
        apply Real.exp_le_exp.mpr
        apply div_le_div_of_nonneg_right _ hr.le
        exact le_mul_of_one_le_left hd (by exact_mod_cast hi)
      rw [pow_one, iteratedDeriv_succ, iteratedDeriv_zero]
      apply (mul_le_mul_of_nonneg_left h₁ hh.le).trans
      calc
        _ = ((2:ℝ)^((1*(1+1)/2):ℕ) * Real.exp (d/r)) * B := by norm_num; field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul he hf (Real.exp_pos _).le (by positivity)) hb
    | succ i =>
      have hm (z : ℂ) (hz : z ∈ ball (0:ℂ) h) : ‖w.f z‖ ≤ B * Real.exp (n*d/r) := by
        apply (ha (closedBall_subset_closedBall hs (ball_subset_closedBall hz))).trans
        apply mul_le_mul_of_nonneg_left _ hb
        rw [Real.exp_le_exp]
        apply le_trans (mul_le_of_le_one_right (by positivity) (show ‖z‖/h ≤ 1 from
          (div_le_one hh).mpr (by simpa only [mem_ball,dist_zero_right] using
            (show dist z 0 ≤ h from le_of_lt hz))))
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show 2 ≤ n by omega)) hd) hr.le
      apply (Strip.cauchy (i+2) hh (w.hol.mono
        (ball_subset_closedBall.trans (closedBall_subset_closedBall hs))) hm).trans
      exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ B * Real.exp (n*d/r))).trans_eq
        (by unfold RadialFactor; ring)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] {μ : Measure X} {Λ : Set X} {A L : ℝ}

theorem cr_weight (μ : Measure X) (Λ : Set X) (x y : X) (φ : Coef X) (ha : A = h*L) :
    let D := (coord μ Λ x).mix (coord μ Λ y) (1/2) (Complex.I/2)
    (h:ℂ) • D.d (weight L φ) = -(((A:ℂ) • D.d φ) * weight L φ) := by
  simp only [Diff.mix,coord,LinearMap.add_apply,LinearMap.smul_apply,dc_weight,ha,
    Complex.ofReal_mul,smul_add,add_mul,smul_mul_assoc]
  module

end
end OnePatch.Concrete
