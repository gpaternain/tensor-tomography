import ChristoffelData

/-! The z acceleration is small term by term. If one of the lower
indices is a z index, its V component supplies σ. In the remaining
case the hypothesis on the Christoffel symbol supplies σ. -/
namespace OnePatch.Physical.Geometry.SprayPoly
open Concrete Complex
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω : Set X} {s : Form X ι} {β : ι → X} {Γ : Gamma X ι} {u v : ι → Coef X}
  {u₀ : ι → ℝ} {d₀ M σ h A : ℝ}

def pieceCap (M : ℝ) := prodCost (prodCost M (smallSlope M)) (smallSlope M)
def accelCap (ι : Type*) [Fintype ι] (M : ℝ) :=
  (Fintype.card (Slot ι):ℝ) * ((Fintype.card (Slot ι):ℝ) * pieceCap M)

theorem pieceCap_pos (hm : 1 ≤ M) : 0 ≤ pieceCap M := by
  have hs := zero_le_one.trans (smallSlope_ge hm)
  have hm' := zero_le_one.trans hm
  unfold pieceCap prodCost
  positivity

theorem accelCap_pos (ι : Type*) [Fintype ι] (hm : 1 ≤ M) : 0 ≤ accelCap ι M := by
  have hs := pieceCap_pos hm
  unfold accelCap
  positivity

namespace Data
variable (d : Data s β Ω Γ u v u₀ d₀ M σ h A)
local notation "b" => (slope u v u₀ d₀)
include d

theorem piece_bound (i k l : Slot ι) (j : Fin 3) :
    Bound s β Ω (A+h) (piece Γ b i k l j) (pieceCap M) := by
  unfold piece
  split
  · exact (((d.gamma_bound i k l).mul (d.factor_bound k)).mul (d.factor_bound l)).neg
  · exact (Bound.zero d.pos).mono d.pos (pieceCap_pos d.big)

theorem piece_small (i : ι) (k l : Slot ι) (j : Fin 3) :
    Bound s β Ω (A+h) (piece Γ b (.inr i) k l j) (pieceCap M * σ) := by
  unfold piece
  split
  · rcases k with k | k
    · rcases l with l | l
      · apply (((d.gamma_small i k l).mul (d.factor_bound (.inl k))).mul
          (d.factor_bound (.inl l))).neg.mono d.pos
        unfold pieceCap prodCost
        exact le_of_eq (by ring)
      · apply (((d.gamma_bound (.inr i) (.inl k) (.inr l)).mul (d.factor_bound (.inl k))).mul
          (d.slope_bound l)).neg.mono d.pos
        unfold pieceCap prodCost
        exact le_of_eq (by ring)
    · apply (((d.gamma_bound (.inr i) (.inr k) l).mul (d.slope_bound k)).mul
        (d.factor_bound l)).neg.mono d.pos
      unfold pieceCap prodCost
      exact le_of_eq (by ring)
  · exact (Bound.zero d.pos).mono d.pos (mul_nonneg (pieceCap_pos d.big) d.sig)

variable [Fintype ι]

theorem accel_bound (i : Slot ι) (j : Fin 3) :
    Bound s β Ω (A+h) (accel Γ b i j) (accelCap ι M) :=
  Bound.sum (fun k => Bound.sum (fun l => d.piece_bound i k l j))

theorem accel_small (i : ι) (j : Fin 3) :
    Bound s β Ω (A+h) (accel Γ b (.inr i) j) (accelCap ι M * σ) := by
  rw [accelCap,mul_assoc,mul_assoc]
  exact Bound.sum (fun k => Bound.sum (fun l => d.piece_small i k l j))

theorem qRaw_bound (j : Fin 4) :
    Bound s β Ω (A+h) (qRaw Γ b j) (accelCap ι M + accelCap ι M) := by
  have hp : accelCap ι M ≤ accelCap ι M + accelCap ι M := le_add_of_nonneg_left (accelCap_pos ι d.big)
  fin_cases j
  · exact (d.accel_bound Y 0).mono d.pos hp
  · exact (d.accel_bound Y 1).add (d.accel_bound S 0)
  · exact (d.accel_bound Y 2).add (d.accel_bound S 1)
  · exact (d.accel_bound S 2).mono d.pos hp

end Data
end
end OnePatch.Physical.Geometry.SprayPoly
