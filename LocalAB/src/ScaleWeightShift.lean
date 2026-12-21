import ScaleWeightSetting
import GraphDual

/-! The large parameter is chosen after the cutoff. Multiplication by
N therefore turns a cutoff-dependent vertical order-zero estimate into
an order-one estimate with small factor ε. -/
namespace OnePatch.Angular.Calculus.FourierData
open MeasureTheory Filter
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 140000

variable {Ψ : ℝ → Type*} {D E X α R : Type*} [AddCommGroup D] [Ring R]
    [NormedAddCommGroup E] [NormedAddCommGroup X] [MeasurableSpace α]
    (F : FourierData (Setting Ψ) D E X α)
    (act : Setting Ψ → R →+* AddMonoid.End D)

def ordered : Scale (Setting Ψ) R D :=
  F.scale (Setting.tail Ψ) act Setting.radius Setting.tends (fun w => w.positive.le)

/-- The parameter s is constant on each Fourier slice. -/
def Matched : Prop := ∀ w z, (F.mode w z).s = w.A * w.N

theorem scale_step (hm : F.Matched) (w : Setting Ψ) (b j : ℤ) (v : D) :
    (w.A * w.N) * ‖F.lift w b (j-1) 0 v‖ ≤ ‖F.lift w b j 0 v‖ := by
  have ha : 0 < w.A := lt_of_lt_of_le (by norm_num) w.large
  have hn : 0 < (w.N : ℝ) := by exact_mod_cast (show 0 < w.N from w.count)
  rw [mul_comm,← le_div_iff₀ (by positivity : 0 < w.A * (w.N:ℝ)),div_eq_inv_mul]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [F.lift_norm w b (j-1) 0 v,F.lift_norm w b j 0 v] with z hz hz'
  rw [hz,hz',← div_eq_inv_mul,le_div_iff₀ (by positivity : 0 < w.A * (w.N:ℝ)),
    mul_right_comm,← hm w z]
  exact mul_le_mul_of_nonneg_right ((F.mode w z).scale b j 0) (norm_nonneg _)

theorem scale_power (hm : F.Matched) (w : Setting Ψ) (b j : ℤ) (v : D) (d : ℕ) :
    (w.A * w.N)^d * ‖F.lift w b (j-d) 0 v‖ ≤ ‖F.lift w b j 0 v‖ := by
  have ha : 0 < w.A := lt_of_lt_of_le (by norm_num) w.large
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ,← sub_sub,pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (F.scale_step hm w b (j-d) v) (by positivity)).trans ih

/-- Scalar action on Fourier data, allowing a complex phase. -/
def Scaled (f : Setting Ψ → ℝ) (P Q : R) : Prop :=
  ∀ w v, ∀ᵐ z ∂F.μ, ‖F.data w (act w Q v) z‖ ≤ f w * ‖F.data w (act w P v) z‖

variable {F act} {P Q : R}

theorem Scaled.lift_le {f : Setting Ψ → ℝ} (h : F.Scaled act f P Q)
    (w : Setting Ψ) (b j : ℤ) (v : D) :
    ‖F.lift w b j 0 (act w Q v)‖ ≤ f w * ‖F.lift w b j 0 (act w P v)‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [F.lift_norm w b j 0 (act w Q v),F.lift_norm w b j 0 (act w P v),
    h w v] with z hz hz' hh
  rw [hz,hz',mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh ((F.mode w z).weight_pos ..).le

/-- All nonnegative integral orders, including s⁰, s and s². -/
theorem vertical_power (hm : F.Matched) {r : ℕ} (d : ℕ)
    (hp : Vertical (F.ordered act) 0 r P)
    (h : F.Scaled act (fun w => (w.A * w.N)^d) P Q) :
    Vertical (F.ordered act) d r Q := by
  intro b j
  obtain ⟨K,hK,hp'⟩ := hp b j
  refine ⟨K,hK,?_⟩
  filter_upwards [hp'] with w hw
  intro v
  have hv := hw v
  rw [sub_zero] at hv
  exact (h.lift_le w b (j-d) v).trans ((F.scale_power hm w b j (act w P v) d).trans hv)

/-- Constants for the unscaled coefficient can depend arbitrarily on
the cutoff and its radius, separately at each pair of weight indices. -/
def CutoffBound (F : FourierData (Setting Ψ) D E X α)
    (act : Setting Ψ → R →+* AddMonoid.End D) (P : R) : Prop :=
  ∀ b j : ℤ, ∃ K : ∀ ε, Ψ ε → ℝ, ∀ᶠ w in Setting.tail Ψ, ∀ v,
    ‖F.lift w b j 0 (act w P v)‖ ≤ K w.radius w.weight * ‖F.lift w b j 0 v‖

theorem cutoff_of_vertical (hp : Vertical (F.ordered act) 0 0 P) : F.CutoffBound act P := by
  intro b j
  obtain ⟨K,_,h⟩ := hp b j
  refine ⟨fun _ _ => K,?_⟩
  filter_upwards [h] with w hw
  intro v
  simpa only [sub_zero,pow_zero,mul_one] using hw v

def Shift (F : FourierData (Setting Ψ) D E X α)
    (act : Setting Ψ → R →+* AddMonoid.End D) (Q : R) : Prop :=
  ∃ P, F.CutoffBound act P ∧ F.Scaled act (fun w => w.N) P Q

theorem Shift.vertical (h : F.Shift act Q) (hm : F.Matched) :
    Vertical (F.ordered act) 1 1 Q := by
  obtain ⟨P,hp,hq⟩ := h
  intro b j
  obtain ⟨K,hK⟩ := hp b j
  refine ⟨1,zero_le_one,?_⟩
  change ∀ᶠ w in Setting.tail Ψ, ∀ v, ‖F.lift w b (j-1) 0 (act w Q v)‖ ≤
    1 * w.radius^1 * ‖F.lift w b j 0 v‖
  filter_upwards [hK,Setting.absorb_cutoff K] with w hw hk
  intro v
  have ha : 0 < w.A := lt_of_lt_of_le (by norm_num) w.large
  rw [pow_one,one_mul]
  refine (hq.lift_le w b (j-1) v).trans ?_
  calc
    _ = w.A⁻¹ * ((w.A * w.N) * ‖F.lift w b (j-1) 0 (act w P v)‖) := by field_simp; ring
    _ ≤ w.A⁻¹ * (K w.radius w.weight * ‖F.lift w b j 0 v‖) :=
      mul_le_mul_of_nonneg_left ((F.scale_step hm w b j (act w P v)).trans (hw v)) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc,← div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)

/-- Apply to N times a derivative of the cutoff together with each
horizontal commutator and their adjoints. -/
theorem shift_coefficient [StarRing R] {ι : Type*} [Fintype ι] {Y : ι → R}
    (G : Graph (F.ordered act) Y) (H : Dual (F.ordered act)) (hm : F.Matched)
    (h : F.Shift act Q) (hx : ∀ i, F.Shift act (bracket (Y i) Q))
    (a : F.Shift act (star Q)) (ax : ∀ i, F.Shift act (bracket (Y i) (star Q))) :
    Bound (F.ordered act) (cGrade 1 1) Q :=
  G.coefficient H (h.vertical hm) (fun i => (hx i).vertical hm)
    (a.vertical hm) (fun i => (ax i).vertical hm)

/-- The scalar operator Z acts by integer multiplication by N. By
including the constant phase i in P this also covers the complex shift.
No weighted estimate for Z is an input. -/
theorem shift_of_count {Z : R} (hZ : ∀ w v, act w Z v = w.N • v)
    (hp : F.CutoffBound act P) : F.Shift act (Z*P) := by
  refine ⟨P,hp,?_⟩
  intro w v
  refine Eventually.of_forall fun z => ?_
  rw [map_mul]
  change ‖F.data w (act w Z (act w P v)) z‖ ≤ _
  rw [hZ,map_nsmul,Pi.smul_apply]
  exact norm_nsmul_le

/-- Centrality propagates the integer factor to every horizontal
commutator and its adjoint. The four inputs are all unscaled. -/
theorem count_coefficient [StarRing R] {ι : Type*} [Fintype ι] {Y : ι → R}
    (G : Graph (F.ordered act) Y) (H : Dual (F.ordered act)) (hm : F.Matched)
    {Z : R} (hZ : ∀ w v, act w Z v = w.N • v)
    (hs : star Z = Z) (hc : ∀ x, Z*x = x*Z)
    (h : F.CutoffBound act P) (hx : ∀ i, F.CutoffBound act (bracket (Y i) P))
    (a : F.CutoffBound act (star P)) (ax : ∀ i, F.CutoffBound act (bracket (Y i) (star P))) :
    Bound (F.ordered act) (cGrade 1 1) (Z*P) := by
  have eq (i : ι) (Q : R) : bracket (Y i) (Z*Q) = Z * bracket (Y i) Q := by
    rw [bracket,bracket,mul_sub,← mul_assoc,← hc (Y i),mul_assoc,mul_assoc]
  have he : star (Z*P) = Z * star P := by rw [star_mul,hs,← hc]
  refine shift_coefficient G H hm (shift_of_count hZ h) ?_ ?_ ?_
  · intro i
    rw [eq]
    exact shift_of_count hZ (hx i)
  · rw [he]
    exact shift_of_count hZ a
  · intro i
    rw [he,eq]
    exact shift_of_count hZ (ax i)

end
end OnePatch.Angular.Calculus.FourierData
