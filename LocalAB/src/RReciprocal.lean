import RTemperate
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ}

theorem temp_diff (hf : HasTemperateGrowth f) :
    HasTemperateGrowth (fderiv ℝ f) := by
  refine ⟨hf.1.fderiv_right (by simp),fun n => ?_⟩
  simpa only [norm_iteratedFDeriv_fderiv] using hf.2 (n+1)

theorem temp_inv (hf : HasTemperateGrowth f) (hl : ∀ x, 1 ≤ f x) :
    HasTemperateGrowth (fun x => (f x)⁻¹) := by
  let g := fun x => (f x)⁻¹
  have hn : ∀ x, f x ≠ 0 := fun x => (zero_lt_one.trans_le (hl x)).ne'
  have hg : ContDiff ℝ ∞ g := hf.1.inv hn
  have hd : fderiv ℝ g = fun x => ((-1:ℝ) * (g x * g x)) • fderiv ℝ f x := by
    funext x
    have q := ((hasFDerivAt_inv (hn x)).comp x
      (hf.1.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ ((fun a : ℝ => a⁻¹) ∘ f) x = _
    rw [q]
    ext v
    simp [g,sq,mul_comm]
  have base : Growth 0 g := by
    refine ⟨hg,fun n hn' => ⟨0,1,fun x => ?_⟩⟩
    have h := hl x
    have h' := zero_lt_one.trans_le h
    rw [Nat.eq_zero_of_le_zero hn']
    simpa [g,Real.norm_eq_abs, abs_of_pos h'] using inv_le_one_of_one_le₀ h
  have grow : ∀ n, Growth n g := by
    intro n
    induction n with
    | zero => exact base
    | succ n ih =>
      have hfd : Growth n (fderiv ℝ g) := by
        rw [hd]
        have a := ih.bilin ih (ContinuousLinearMap.mul ℝ ℝ)
        have b := (finite_growth (X := X) (HasTemperateGrowth.const (-1:ℝ)) n).bilin a
          (ContinuousLinearMap.mul ℝ ℝ)
        exact b.bilin (finite_growth (temp_diff hf) n) (ContinuousLinearMap.lsmul ℝ ℝ)
      refine ⟨hg,fun m hm => ?_⟩
      cases m with
      | zero => exact base.2 _ le_rfl
      | succ m =>
        simpa only [norm_iteratedFDeriv_fderiv] using hfd.2 m (Nat.le_of_succ_le_succ hm)
  exact ⟨hg,fun n => (grow n).2 _ le_rfl⟩

theorem temp_pow (hf : HasTemperateGrowth f) (n : ℕ) :
    HasTemperateGrowth (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using (HasTemperateGrowth.const (E := X) (1:ℝ))
  | succ n ih => simpa only [pow_succ] using temp_mul ih hf

theorem temp_zpow (hf : HasTemperateGrowth f) (hl : ∀ x, 1 ≤ f x) (n : ℤ) :
    HasTemperateGrowth (fun x => f x ^ n) := by
  cases n with
  | ofNat n => simpa using temp_pow hf n
  | negSucc n => simpa [zpow_negSucc,inv_pow] using temp_pow (temp_inv hf hl) (n+1)

end
end OnePatch.Angular.Calculus.Realization
