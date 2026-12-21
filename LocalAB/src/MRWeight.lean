import MPHLinear
import MWTube

/-! Pointwise physical weights and the norm comparisons they imply. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Real OnePatch.Packets
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6500
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
variable {Ψ : ℝ → Type*} {C : Coefficients E Ψ}
    {U : (Family E Ψ)ˣ} {P F χ D : Family E Ψ}

variable {w : Setting Ψ} {p : ℝ × E → E → ℝ}

def Multiplies (w : Setting Ψ) (U : (Family E Ψ)ˣ) (p : ℝ × E → E → ℝ) : Prop :=
  ∀ v : Test E, ∀ y q, physical (action w (U.val : Family E Ψ) v) y q =
    attenuate (p y) w.N (physical v y) q

theorem Multiplies.matches (h : Multiplies w U p) (v : Test E) :
    MatchesWeight U w v p := by
  let y := action w (filterOp E Ψ) v
  refine ⟨physical y,physical_match y,?_⟩
  rw [show (fun z => attenuate (p z) w.N (physical y z)) =
    physical (action w (U.val : Family E Ψ) y) from
      funext fun z => funext fun q => (h y z q).symm]
  exact physical_match _

theorem Multiplies.contract (h : Multiplies w U p) (hp : ∀ y q, p y q ≤ 0)
    (v : Test E) : ‖action w (U.val : Family E Ψ) v‖ ≤ ‖v‖ := by
  refine le_trans ((physical_match _).compare (physical_match v) zero_le_one ?_) (one_mul _).le
  intro y q
  rw [h v,attenuate,norm_mul,Complex.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hp y q))) (norm_nonneg _)

theorem Multiplies.off (h : Multiplies w U p) (v : Test E)
    (hv : ∀ y q, p y q ≠ -10 → physical v y q = 0) :
    ‖action w (U.val : Family E Ψ) v‖ ≤ exp (-10*w.N)*‖v‖ := by
  refine (physical_match _).compare (physical_match v) (exp_pos _).le ?_
  intro y q
  rw [h v,attenuate,norm_mul,Complex.norm_of_nonneg (exp_pos _).le]
  by_cases hx : p y q = -10
  · rw [hx,mul_comm (w.N:ℝ)]
  rw [hv y q hx,norm_zero,mul_zero,mul_zero]

theorem Multiplies.plateau (h : Multiplies w U p) (v : Test E)
    (y : ℝ × E) (q : E) (hv : p y q = 0) :
    physical (action w (U.val : Family E Ψ) v) y q = physical v y q := by
  simp [h v y q,attenuate,hv]

end
end OnePatch.Angular.Calculus.Realization
