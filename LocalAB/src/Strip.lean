import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A half-disc barrier for Banach-valued holomorphic translates.
The real diameter bound is a bound on a norm, e.g. on a translated
L² box. The coarse exponent on the complex disc may be O(1/h). -/
namespace OnePatch.Strip
open Complex Set Metric
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F} {R C M h : ℝ}

def barrier (R a : ℝ) (z : ℂ) : ℂ :=
  z * z - (2 : ℂ) * I * a * R * z

theorem real_part (R a : ℝ) (z : ℂ) :
    (barrier R a z).re = z.re^2 - z.im^2 + 2 * R * (a * z.im) := by
  simp [barrier, Complex.mul_re, Complex.mul_im]
  ring

def cap (R a : ℝ) := closedBall (0:ℂ) R ∩ {z : ℂ | 0 ≤ a * z.im}

theorem cap_closed (R a : ℝ) : IsClosed (cap R a) :=
  isClosed_closedBall.inter (isClosed_le continuous_const (continuous_const.mul continuous_im))

theorem cap_edge (R a : ℝ) (z : ℂ) (hz : z ∈ frontier (cap R a)) :
    z ∈ cap R a ∧ (‖z‖ = R ∨ a * z.im = 0) := by
  have hz' : z ∈ cap R a := (cap_closed R a).closure_eq ▸ frontier_subset_closure hz
  have h₁ : ‖z‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hz'.1
  have h₂ : 0 ≤ a * z.im := hz'.2
  refine ⟨hz', or_iff_not_imp_left.mpr (fun h => ?_)⟩
  by_contra hn
  have ho : IsOpen (ball (0:ℂ) R ∩ {w : ℂ | 0 < a * w.im}) :=
    isOpen_ball.inter (isOpen_lt continuous_const (continuous_const.mul continuous_im))
  apply hz.2
  refine mem_interior.mpr ⟨_,?_,ho,?_, lt_of_le_of_ne h₂ (Ne.symm hn)⟩
  · exact fun y hw => ⟨ball_subset_closedBall hw.1, (show 0 < a * y.im from hw.2).le⟩
  · simpa only [mem_ball,dist_zero_right] using lt_of_le_of_ne h₁ h

theorem half (a : ℝ) (ha : a^2 = 1) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hd : DifferentiableOn ℂ f (closedBall 0 R))
    (diam : ∀ z ∈ closedBall (0:ℂ) R, z.im = 0 → ‖f z‖ ≤ M)
    (big : ∀ z ∈ closedBall (0:ℂ) R, ‖f z‖ ≤ M * Real.exp (C * R^2))
    {z : ℂ} (hz : z ∈ cap R a) :
    ‖f z‖ ≤ M * Real.exp (C * (barrier R a z).re) := by
  let g (w : ℂ) := Complex.exp (-(C:ℂ) * barrier R a w) • f w
  have gd : DifferentiableOn ℂ g (closedBall 0 R) := by
    have he : Differentiable ℂ (fun w => Complex.exp (-(C:ℂ) * barrier R a w)) := by
      unfold barrier
      fun_prop
    exact he.differentiableOn.smul hd
  have equiv (w : ℂ) : ‖g w‖ ≤ M ↔ ‖f w‖ ≤ M * Real.exp (C * (barrier R a w).re) := by
    simp only [g,norm_smul,Complex.norm_exp,neg_mul,Complex.neg_re,Complex.re_ofReal_mul,
      Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    rw [mul_comm]
  apply (equiv z).mp
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall.subset (inter_subset_left (t := {z : ℂ | 0 ≤ a * z.im})
      (s := closedBall (0:ℂ) R))) ?_ ?_ (subset_closure hz)
  · apply DifferentiableOn.diffContOnCl
    rw [show closure (closedBall (0:ℂ) R ∩ {z : ℂ | 0 ≤ a * z.im}) = cap R a from
      (cap_closed R a).closure_eq]
    exact gd.mono inter_subset_left
  intro w hw
  apply (equiv w).mpr
  obtain ⟨hw',h⟩ := cap_edge R a w hw
  have hid : ‖w‖^2 = w.re^2 + w.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; ring
  rw [real_part]
  rcases h with h | h
  · apply (big w hw'.1).trans
    apply mul_le_mul_of_nonneg_left _ hM
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hC
    have hs : (a * w.im)^2 = w.im^2 := by rw [mul_pow, ha,one_mul]
    have hle : a * w.im ≤ R := by
      have hr : 0 ≤ R := h ▸ norm_nonneg w
      rw [h] at hid
      nlinarith [sq_nonneg w.re]
    have hpos : 0 ≤ a * w.im := hw'.2
    rw [h] at hid
    nlinarith [mul_nonneg hpos (sub_nonneg.mpr hle)]
  · have hi : w.im = 0 := (mul_eq_zero.mp h).resolve_left (by intro ha'; simp [ha'] at ha)
    apply (diam w hw'.1 hi).trans
    apply le_mul_of_one_le_right hM
    apply Real.one_le_exp_iff.mpr
    rw [hi]
    simpa using mul_nonneg hC (sq_nonneg w.re)

theorem propagation (hR : 0 < R) (hh : 0 < h) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hd : DifferentiableOn ℂ f (closedBall 0 R))
    (diam : ∀ z ∈ closedBall (0:ℂ) R, z.im = 0 → ‖f z‖ ≤ M)
    (big : ∀ z ∈ closedBall (0:ℂ) R, ‖f z‖ ≤ M * Real.exp (C / h))
    {z : ℂ} (hz : z ∈ closedBall (0:ℂ) R) :
    ‖f z‖ ≤ M * Real.exp ((3*C/R) * (‖z‖/h)) := by
  have hz' : ‖z‖ ≤ R := by simpa only [mem_closedBall,dist_zero_right] using hz
  obtain ⟨a,ha,hz₀⟩ : ∃ a : ℝ, a^2 = 1 ∧ 0 ≤ a * z.im := by
    rcases le_total 0 z.im with hn|hn
    · exact ⟨1,by norm_num,by simpa⟩
    · exact ⟨-1,by norm_num,by simpa⟩
  let D := C / h / R^2
  have hD : 0 ≤ D := by unfold D; positivity
  have hbig : ∀ z ∈ closedBall (0:ℂ) R, ‖f z‖ ≤ M * Real.exp (D * R^2) := by
    simpa only [D,div_mul_cancel₀ _ (pow_ne_zero 2 hR.ne')] using big
  apply (half a ha hD hM hd diam hbig (z:=z) ⟨hz,hz₀⟩).trans
  apply mul_le_mul_of_nonneg_left _ hM
  rw [Real.exp_le_exp,real_part]
  have hid : ‖z‖^2 = z.re^2 + z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; ring
  have hi : a * z.im ≤ ‖z‖ := by
    have he : (a * z.im)^2 = z.im^2 := by rw [mul_pow,ha,one_mul]
    nlinarith [sq_nonneg z.re,norm_nonneg z]
  calc
    _ ≤ D * (3 * R * ‖z‖) := by
      apply mul_le_mul_of_nonneg_left _ hD
      nlinarith [mul_le_mul_of_nonneg_left hi hR.le, sq_nonneg z.im,
        mul_le_mul_of_nonneg_left hz' (norm_nonneg z)]
    _ = _ := by unfold D; field_simp; ring

variable [CompleteSpace F]

/-- Iterated Cauchy estimate. A geometric sequence of radii suffices
because only finitely many fixed orders occur in the spray. -/
theorem cauchy (j : ℕ) {h : ℝ} (hh : 0 < h)
    (hd : DifferentiableOn ℂ f (ball 0 h)) (hb : ∀ z ∈ ball (0:ℂ) h, ‖f z‖ ≤ M) :
    h^j * ‖iteratedDeriv j f 0‖ ≤ (2:ℝ)^(j*(j+1)/2) * M := by
  induction j generalizing f h M with
  | zero => simpa using hb 0 (mem_ball_self hh)
  | succ j ih =>
    have hd' := (hd.deriv isOpen_ball).mono (ball_subset_ball (show h/2 ≤ h by linarith))
    have hh' : 0 < h/2 := half_pos hh
    have hb' (z : ℂ) (hz : z ∈ ball (0:ℂ) (h/2)) : ‖deriv f z‖ ≤ M / (h/2) := by
      have hsub : closedBall z (h/2) ⊆ ball (0:ℂ) h := by
        intro y hy
        rw [mem_ball] at hz ⊢
        rw [mem_closedBall] at hy
        linarith [dist_triangle y z 0]
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hh' (hd.diffContOnCl_ball hsub)
        fun w hw => hb _ (hsub (sphere_subset_closedBall hw))
    have he := ih hh' hd' hb'
    rw [iteratedDeriv_succ']
    have hexp : (j+1)*(j+1+1)/2 = j*(j+1)/2 + (j+1) := by
      rw [show (j+1)*(j+1+1) = j*(j+1) + (j+1)*2 by ring]
      omega
    rw [hexp,pow_add]
    calc
      _ = (h/2)^j * ‖iteratedDeriv j (deriv f) 0‖ * ((h/2)*2^(j+1)) := by
        rw [div_pow,pow_succ,pow_succ]; field_simp; ring
      _ ≤ (2:ℝ)^(j*(j+1)/2) * (M/(h/2)) * ((h/2)*2^(j+1)) :=
        mul_le_mul_of_nonneg_right he (by positivity)
      _ = _ := by field_simp; rw [pow_add]; ring

theorem scaled_jet (j : ℕ) (hR : 0 < R) (hh : 0 < h) (hsmall : h ≤ R)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hd : DifferentiableOn ℂ f (closedBall 0 R))
    (diam : ∀ z ∈ closedBall (0:ℂ) R, z.im = 0 → ‖f z‖ ≤ M)
    (big : ∀ z ∈ closedBall (0:ℂ) R, ‖f z‖ ≤ M * Real.exp (C/h)) :
    h^j * ‖iteratedDeriv j f 0‖ ≤ (2:ℝ)^(j*(j+1)/2) * (M * Real.exp (3*C/R)) := by
  have hs : ball (0:ℂ) h ⊆ closedBall (0:ℂ) R :=
    (ball_subset_ball hsmall).trans ball_subset_closedBall
  apply cauchy j hh (hd.mono hs)
  intro z hz
  apply (propagation hR hh hC hM hd diam big (hs hz)).trans
  apply mul_le_mul_of_nonneg_left _ hM
  rw [Real.exp_le_exp]
  apply mul_le_of_le_one_right (by positivity)
  rw [div_le_one hh]
  simpa only [mem_ball,dist_zero_right] using (show dist z 0 ≤ h from le_of_lt hz)

end
end OnePatch.Strip
