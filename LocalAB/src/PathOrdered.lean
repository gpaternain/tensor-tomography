import PathNumeric
import JetBounds

/-! First normal ordering. The input multiplier is either real or has
a factor A. Every changed step costs A or h, even if the derivative
in that step lands on the rightmost radial coordinate. -/
namespace OnePatch.Physical.Geometry
open Concrete MeasureTheory Curvature Complex
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω D : Set X} {W b w : Coef X} {T : X} {h A M K : ℝ}

theorem Jet.scaleI {n : ℕ} (hb : Jet Ω D n b K) (ha : 0 ≤ A) :
    Jet Ω D n ((-I*(A:ℂ)) • b) (A*K) := by
  simpa only [scaled_I_norm ha] using hb.scale (-I*(A:ℂ))

/-- The initial multiplier and all its successors are bounded. If
the multiplier is not real, one also has an extra factor A+h. -/
structure PathBound (Ω D : Set X) (k : ℕ) (b : Coef X) (B R : ℝ) : Prop where
  jet : Jet Ω D k b B
  extra : Normal.conjugate b = b ∨ Jet Ω D k b (B*R)

theorem path_real (hM : 1 ≤ M) (hb : Jet Ω D 11 b M) (hr : Normal.conjugate b = b) :
    PathBound Ω D 11 b (pathCap M 0) (A+h) := by
  refine ⟨hb.mono ?_,.inl hr⟩
  rw [pathCap,pow_zero,one_mul]
  exact le_mul_of_one_le_right (zero_le_one.trans hM) hM

theorem path_one (hM : 1 ≤ M) :
    PathBound Ω D 11 1 (pathCap M 0) (A+h) :=
  path_real hM ((Jet.one _ _ _).mono hM) coeff_conj_one

theorem path_shift (hM : 1 ≤ M) (ha : 0 ≤ A) (ha' : A ≤ M) (hh : 0 ≤ h)
    (hw : Jet Ω D 11 (dc T W) M) :
    PathBound Ω D 11 (Normal.shift A W T) (pathCap M 0) (A+h) := by
  have hm := zero_le_one.trans hM
  have ht := hw.scaleI ha
  rw [pathCap,pow_zero,one_mul]
  refine ⟨ht.mono (mul_le_mul_of_nonneg_right ha' hm),.inr (ht.mono ?_)⟩
  rw [mul_comm A M]
  exact mul_le_mul (le_mul_of_one_le_right hm hM) (le_add_of_nonneg_right hh) ha
    (mul_self_nonneg _)

theorem path_bound (hM : 1 ≤ M) (ha : 0 ≤ A) (ha' : A ≤ M)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (ht : T ∈ D)
    (hw : Jet Ω D 11 w (A*M)) (hb : PathBound Ω D 11 b (pathCap M 0) (A+h))
    {n : ℕ} (hn : n ≤ 3) (p : Normal.Path n) :
    PathBound Ω D (11-n) (Normal.coeff h (dc T) w b p) (pathCap M n) (A+h) := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    have hk : 11-(n+1) ≤ 11-n := by omega
    have hm := pathCap_mono M (Nat.le_succ n)
    have hr := ih (by omega) (Fin.tail p)
    rw [Normal.coeff]
    split
    · refine ⟨(hr.jet.lower hk).mono hm,?_⟩
      rcases hr.extra with he|he
      · exact .inl he
      · exact .inr ((he.lower hk).mono (mul_le_mul_of_nonneg_right hm (add_nonneg ha hh)))
    · have h₁ := (hw.lower (Nat.sub_le 11 (n+1))).mul (hr.jet.lower hk)
      have h₂ := (hr.jet.lower (show 11-(n+1)+1 ≤ 11-n by omega)).deriv ht
      have hs := h₁.add (h₂.scaleI hh)
      have hb' := pathCap_step hM ha ha' hh hh' n
      exact ⟨hs.mono hb'.1,.inr (hs.mono hb'.2)⟩

theorem path_bound_eight (hM : 1 ≤ M) (ha : 0 ≤ A) (ha' : A ≤ M)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (ht : T ∈ D)
    (hw : Jet Ω D 11 w (A*M)) (hb : PathBound Ω D 11 b (pathCap M 0) (A+h))
    {n : ℕ} (hn : n ≤ 3) (p : Normal.Path n) :
    PathBound Ω D 8 (Normal.coeff h (dc T) w b p) (pathCap M 3) (A+h) := by
  have he := path_bound hM ha ha' hh hh' ht hw hb hn p
  have hk : 8 ≤ 11-n := by omega
  have hm := pathCap_mono M hn
  refine ⟨(he.jet.lower hk).mono hm,?_⟩
  rcases he.extra with hr|hr
  · exact .inl hr
  · exact .inr ((hr.lower hk).mono (mul_le_mul_of_nonneg_right hm (add_nonneg ha hh)))

end
end OnePatch.Physical.Geometry
