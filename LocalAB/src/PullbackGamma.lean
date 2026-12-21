import PullbackJets
import ChristoffelData

/-! The coordinate Christoffel symbols of the rescaled spray.
The common bound is chosen on the fixed ball, before the scale σ.
Only the transverse output with two axial inputs needs to vanish. -/
namespace OnePatch.Physical.Geometry.Pullback
open Concrete Set
open scoped ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Ω D : Set X} {z : Y} {L : X →L[ℝ] Y} {f : Coef Y}
  {n : ℕ} {M C σ : ℝ}

open SprayPoly

variable {ι : Type*}

/-- The linear and constant parts of the affine map may depend on σ. -/
def gamma (z : Y) (L : X →L[ℝ] Y) (g : Slot ι → Slot ι → Slot ι → Y → ℝ)
    (hg : ∀ i k l, ContDiff ℝ ∞ (g i k l)) : Gamma X ι :=
  fun i k l => affine z L (ofReal (hg i k l))

def SmallAtOrigin {ι : Type*} {Y : Type*} [Zero Y]
    (g : Slot ι → Slot ι → Slot ι → Y → ℝ) : Prop :=
  ∀ (i : ι) (k l : Bool), g (.inr i) (.inl k) (.inl l) 0 = 0

/- Polarization of the vanishing of the transverse acceleration at
the origin for slopes t = 0, 1, −1. -/
omit [NormedSpace ℝ Y] in
theorem small_of_symmetric {g : Slot ι → Slot ι → Slot ι → Y → ℝ}
    (sym : ∀ i : ι, g (.inr i) S SprayPoly.Y 0 = g (.inr i) SprayPoly.Y S 0)
    (axis : ∀ (i : ι) (t : ℝ), g (.inr i) S S 0 +
      (g (.inr i) S SprayPoly.Y 0 + g (.inr i) SprayPoly.Y S 0)*t +
        g (.inr i) SprayPoly.Y SprayPoly.Y 0*t^2 = 0) :
    SmallAtOrigin g := by
  intro i k l
  have h := sym i
  have h' := axis i
  simp only [S,SprayPoly.Y] at h h'
  cases k <;> cases l <;> linarith only [h,h' 0,h' 1,h' (-1)]

variable {g : Slot ι → Slot ι → Slot ι → Y → ℝ}
    {hg : ∀ i k l, ContDiff ℝ ∞ (g i k l)}

structure Uniform {g : Slot ι → Slot ι → Slot ι → Y → ℝ}
    (hg : ∀ i k l, ContDiff ℝ ∞ (g i k l)) (C M : ℝ) : Prop where
  big : 1 ≤ M
  cap : ∀ i k l, Bounds (ofReal (hg i k l)) C 12 M

theorem uniform [FiniteDimensional ℝ Y] [Fintype ι]
    (hg : ∀ i k l, ContDiff ℝ ∞ (g i k l)) (C : ℝ) :
    ∃ M, Uniform hg C M := by
  let J := Slot ι × Slot ι × Slot ι
  have hb (j : J) := exists_bounds (ofReal (hg j.1 j.2.1 j.2.2)) C 12
  choose K hK using hb
  have hp (j : J) : 0 ≤ K j := (hK j).pos
  refine ⟨1 + ∑ j, K j, le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => hp j)),?_⟩
  intro i k l
  exact (hK (i,k,l)).mono ((Finset.single_le_sum (f := K) (fun j _ => hp j)
    (Finset.mem_univ (i,k,l))).trans (le_add_of_nonneg_left zero_le_one))

theorem gamma_bounds (p : Scale Ω D z L C σ)
    (b : Uniform hg C M) (h₀ : SmallAtOrigin g) :
    let Γ := gamma z L g hg
    (∀ i k l, Normal.conjugate (Γ i k l) = Γ i k l) ∧
    (∀ i k l, Jet Ω D 12 (Γ i k l) (C^12*M)) ∧
    (∀ (i : ι) (k l : Bool), Jet Ω D 12
      (Γ (.inr i) (.inl k) (.inl l)) (C^12*M*σ)) := by
  refine ⟨fun i k l => affine_real z L (hg i k l),fun i k l => p.jet (b.cap i k l),?_⟩
  intro i k l
  apply p.vanishing (n := 11) (b.cap (.inr i) (.inl k) (.inl l))
  change (g (.inr i) (.inl k) (.inl l) 0 : ℂ) = 0
  rw [h₀ i k l,Complex.ofReal_zero]

end
end OnePatch.Physical.Geometry.Pullback
