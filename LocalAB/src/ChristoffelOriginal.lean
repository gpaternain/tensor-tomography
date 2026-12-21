import ChristoffelAccel

/-! Explicit uniform estimates for all three original coefficient lists.
The price of c accounts for the factor −ih before pairing, so no
reality condition on the term after multiplication by −ih is used. -/
namespace OnePatch.Physical.Geometry.SprayPoly
open Concrete Complex
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
  {Ω : Set X} {s : Form X ι} {β : ι → X} {Γ : Gamma X ι} {u v : ι → Coef X}
  {u₀ : ι → ℝ} {d₀ M σ h A : ℝ}

def qCap (ι : Type*) [Fintype ι] (M : ℝ) := M * (accelCap ι M + accelCap ι M)
def gCap (ι : Type*) [Fintype ι] (M : ℝ) := accelCap ι M + prodCost (smallSlope M) (accelCap ι M)
def cCap (ι : Type*) [Fintype ι] (M m : ℝ) := 2*(‖m-1‖*(M*accelCap ι M))
def cap (ι : Type*) [Fintype ι] (M m : ℝ) :=
  max (max M (bigSlope M)) (max (qCap ι M) (max (gCap ι M) (cCap ι M m)))

theorem cap_ge (ι : Type*) [Fintype ι] (M m : ℝ) : M ≤ cap ι M m :=
  (le_max_left _ _).trans (le_max_left _ _)

namespace Data
variable (d : Data s β Ω Γ u v u₀ d₀ M σ h A)
local notation "b" => (slope u v u₀ d₀)
include d

theorem original_q (m : ℝ) (j : Fin 4) :
    Original s β Ω (cap ι M m) σ h A (q Γ b d₀ j) := by
  have hm : qCap ι M ≤ cap ι M m := (le_max_left _ _).trans (le_max_right _ _)
  have he := d.qRaw_bound j
  have hp : ‖d₀‖ * (accelCap ι M + accelCap ι M) ≤ cap ι M m * σ :=
    (mul_le_mul_of_nonneg_right d.radius he.jet.pos).trans
      ((show M*σ*(accelCap ι M + accelCap ι M) = qCap ι M * σ by unfold qCap; ring).trans_le
        (mul_le_mul_of_nonneg_right hm d.sig))
  have ht := (he.scale d₀).mono d.pos hp
  exact ⟨ht.jet,ht.imag⟩

theorem original_g (m : ℝ) (j : ι × Fin 3) :
    Original s β Ω (cap ι M m) σ h A (g Γ b j) := by
  have hm : gCap ι M ≤ cap ι M m :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have he := (d.accel_small j.1 j.2).sub ((d.slope_bound j.1).mul (d.accel_bound S j.2))
  have hp : accelCap ι M * σ + prodCost (smallSlope M * σ) (accelCap ι M) ≤ cap ι M m * σ := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hm d.sig)
    unfold gCap prodCost
    exact le_of_eq (by ring)
  have ht := he.mono d.pos hp
  exact ⟨ht.jet,ht.imag⟩

theorem original_c (m : ℝ) (j : Fin 3) :
    Original s β Ω (cap ι M m) σ h A (c Γ b d₀ h m j) := by
  have hm : cCap ι M m ≤ cap ι M m :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have he := (((d.accel_bound S j).scale d₀).scale (m-1)).source d.hh d.hh' d.ha
  have hp : 2*(‖m-1‖*(‖d₀‖*accelCap ι M)) ≤ cap ι M m * σ := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hm d.sig)
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right d.radius (accelCap_pos ι d.big))
      (norm_nonneg (m-1))) (by norm_num : (0:ℝ) ≤ 2)).trans
    unfold cCap
    exact le_of_eq (by ring)
  have ht := he.mono d.pos hp
  exact ⟨ht.jet,ht.imag⟩

theorem original (m : ℝ)
    (hq : s.q = q Γ b d₀) (hg : s.g = g Γ b) (hc : s.c = c Γ b d₀ h m) :
    (∀ i, Original s β Ω (cap ι M m) σ h A (s.q i)) ∧
    (∀ i, Original s β Ω (cap ι M m) σ h A (s.g i)) ∧
    (∀ i, Original s β Ω (cap ι M m) σ h A (s.c i)) := by
  rw [hq,hg,hc]
  exact ⟨d.original_q m,d.original_g m,d.original_c m⟩

theorem tail (m : ℝ) {W : Coef X} (hb : s.b = B u v)
    (hq : s.q = q Γ b d₀) (hg : s.g = g Γ b) (hc : s.c = c Γ b d₀ h m)
    (hr : Jet Ω (full s β) 12 s.r M) (he : Normal.conjugate s.r = s.r)
    (hw : ∀ x ∈ tang s, Jet Ω (full s β) 11 (dc x W) M) :
    TailData s β Ω W (cap ι M m) σ h A := by
  obtain ⟨h₁,h₂,h₃⟩ := d.original m hq hg hc
  have hk := cap_ge ι M m
  refine ⟨d.big.trans hk,d.sig,d.sig',d.hh,d.hh',d.ha,d.ha'.trans hk,
    hr.mono hk,he,?_,fun x hx => (hw x hx).mono hk,h₁,h₂,h₃⟩
  intro i
  rw [hb]
  exact (d.B_bound i).jet.mono ((le_max_right _ _).trans (le_max_left _ _))

end Data
end
end OnePatch.Physical.Geometry.SprayPoly
