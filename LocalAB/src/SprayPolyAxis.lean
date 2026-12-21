import SprayPolyVanish
import PullbackGamma

/-! The exact projective condition expressed using the polynomial
from the spray gives the vanishing used in the affine pullback. -/
namespace OnePatch.Physical.Geometry.SprayPoly
open Concrete
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
    {Γ : Slot ι → Slot ι → Slot ι → X → ℝ}

def coefficients (hΓ : ∀ i k l, ContDiff ℝ ∞ (Γ i k l)) : Gamma X ι :=
  fun i k l => Pullback.ofReal (hΓ i k l)

def projective (a : Gamma X ι) (b : ι → Coef X) (t : Coef X) (i : ι) :=
  G a b t (.inr i) - b i * G a b t S

theorem projective_eval (a : Gamma X ι) (b : ι → Coef X) (R : Coef X) (i : ι) :
    eval (fun j => g a b (i,j)) R = projective a b (-R) i := g_eq a b R i

theorem projective_iff (hΓ : ∀ i k l, ContDiff ℝ ∞ (Γ i k l))
    (hs : ∀ i : ι, Γ (.inr i) S Y 0 = Γ (.inr i) Y S 0) :
    (∀ (i : ι) (t : ℝ),
       (projective (coefficients hΓ) (fun _ => 0) ((t:ℂ) • (1:Coef X)) i).val 0 = 0)
       ↔ Pullback.SmallAtOrigin Γ := by
  have hz (i : ι) (t : ℝ) :
      projective (coefficients hΓ) (fun _ => 0) ((t:ℂ) • (1:Coef X)) i =
        G (coefficients hΓ) (fun _ => 0) ((t:ℂ) • (1:Coef X)) (.inr i) := by
    rw [projective,zero_mul,sub_zero]
  simp only [hz]
  constructor
  · intro hg i k l
    have hσ : (coefficients hΓ (.inr i) S Y).val 0 =
        (coefficients hΓ (.inr i) Y S).val 0 :=
      congrArg Complex.ofReal (hs i)
    have h := vanish (coefficients hΓ) i 0 hσ (hg i) k l
    exact Complex.ofReal_eq_zero.mp h
  · intro h i t
    have he (k l : Bool) : (coefficients hΓ (.inr i) (.inl k) (.inl l)).val 0 = 0 :=
      Complex.ofReal_eq_zero.mpr (h i k l)
    rw [axis_value]
    simp only [S,Y,he,zero_mul,add_zero,neg_zero]

end
end OnePatch.Physical.Geometry.SprayPoly
