import SprayPoly
import ChristoffelJet

/-! All slope estimates come from the algebraic decomposition of the
complex slope. In particular no inverse power of A enters the bounds. -/
namespace OnePatch.Physical.Geometry.SprayPoly
open Concrete Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω : Set X} {s : Form X ι} {β : ι → X} {Γ : Gamma X ι} {u v : ι → Coef X}
  {u₀ : ι → ℝ} {d₀ M σ h A : ℝ}

structure Data (s : Form X ι) (β : ι → X) (Ω : Set X) (Γ : Gamma X ι)
    (u v : ι → Coef X) (u₀ : ι → ℝ) (d₀ M σ h A : ℝ) : Prop where
  big : 1 ≤ M
  sig : 0 ≤ σ
  sig' : σ ≤ 1
  hh : 0 ≤ h
  hh' : h ≤ 1
  ha : 0 ≤ A
  ha' : A ≤ M
  centre : ∀ i, ‖u₀ i‖ ≤ M*σ
  radius : ‖d₀‖ ≤ M*σ
  ur : ∀ i, Normal.conjugate (u i) = u i
  vr : ∀ i, Normal.conjugate (v i) = v i
  uj : ∀ i, Jet Ω (full s β) 12 (u i) 1
  vj : ∀ i, Jet Ω (full s β) 12 (v i) (2*M)
  vt : ∀ i, Jet Ω (tang s) 12 (v i) (2*A)
  real : ∀ i k l, Normal.conjugate (Γ i k l) = Γ i k l
  all : ∀ i k l, Jet Ω (full s β) 12 (Γ i k l) M
  small : ∀ (i : ι) (k l : Bool),
    Jet Ω (full s β) 12 (Γ (.inr i) (.inl k) (.inl l)) (M*σ)

/-- Uniform bounds for the rescaled and the original slopes. -/
def bigSlope (M : ℝ) := 4 + 2*M
def smallSlope (M : ℝ) := M + M*bigSlope M

theorem bigSlope_nonneg (hm : 1 ≤ M) : 0 ≤ bigSlope M := by
  unfold bigSlope
  linarith only [hm]

theorem smallSlope_ge (hm : 1 ≤ M) : 1 ≤ smallSlope M :=
  hm.trans (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hm) (bigSlope_nonneg hm)))

namespace Data
variable (d : Data s β Ω Γ u v u₀ d₀ M σ h A)
include d

theorem pos : 0 ≤ A+h := add_nonneg d.ha d.hh

theorem B_bound (i : ι) :
    Bound s β Ω (A+h) (B u v i) (bigSlope M) := by
  constructor
  · apply ((d.uj i).add ((d.vj i).scale I)).mono
    rw [norm_I,bigSlope]
    linarith
  · rw [B,conj_add,conj_scale,conj_I,d.ur,d.vr,neg_smul,
        show u i + I • v i - (u i + -(I • v i)) = I • v i + I • v i by abel]
    have hu := ((d.vt i).lower (show 11 ≤ 12 by decide)).scale I
    apply (hu.add hu).mono
    rw [norm_I,bigSlope]
    have hm := zero_le_one.trans d.big
    linarith only [d.hh,mul_nonneg hm d.pos]

theorem slope_bound (i : ι) :
    Bound s β Ω (A+h) (slope u v u₀ d₀ i) (smallSlope M * σ) := by
  have h₀ : Bound s β Ω (A+h) 1 1 := Bound.one d.pos
  apply ((h₀.scale (u₀ i)).add ((d.B_bound i).scale d₀)).mono d.pos
  rw [mul_one,smallSlope]
  exact (add_le_add (d.centre i) (mul_le_mul_of_nonneg_right d.radius
    (bigSlope_nonneg d.big))).trans_eq (by ring)

theorem factor_bound (i : Slot ι) :
    Bound s β Ω (A+h) (factor (slope u v u₀ d₀) i) (smallSlope M) := by
  have hs := smallSlope_ge d.big
  have h₀ : Bound s β Ω (A+h) 1 (smallSlope M) := (Bound.one d.pos).mono d.pos hs
  rcases i with b|i
  · cases b
    · exact h₀.neg
    · exact h₀
  · exact (d.slope_bound i).mono d.pos
      (mul_le_of_le_one_right (zero_le_one.trans hs) d.sig')

theorem gamma_bound (i k l : Slot ι) : Bound s β Ω (A+h) (Γ i k l) M :=
  Bound.real (d.all i k l) (d.real i k l) d.pos

theorem gamma_small (i : ι) (k l : Bool) :
    Bound s β Ω (A+h) (Γ (.inr i) (.inl k) (.inl l)) (M*σ) :=
  Bound.real (d.small i k l) (d.real _ _ _) d.pos

end Data
end
end OnePatch.Physical.Geometry.SprayPoly
