import MPHSchwartz
import RWindow

/-! A polynomial phase of modulus one preserves Schwartz decay. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6200

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem bounded_exp_temp {f : X → ℂ} (hf : HasTemperateGrowth f)
    (h : ∀ x, (f x).re = 0) : HasTemperateGrowth (fun x => Complex.exp (f x)) := by
  let g := fun x => Complex.exp (f x)
  have hg : ContDiff ℝ ∞ g := hf.1.cexp
  have hd : fderiv ℝ g = fun x => g x • fderiv ℝ f x :=
    funext fun x => (hf.1.differentiable (by simp) x).hasFDerivAt.cexp.fderiv
  have hp : HasTemperateGrowth (fderiv ℝ f) := by
    refine ⟨hf.1.fderiv_right (by simp),fun n => ?_⟩
    simpa only [norm_iteratedFDeriv_fderiv] using hf.2 (n+1)
  have base : Growth 0 g := by
    refine ⟨hg,fun n hn => ⟨0,1,fun x => ?_⟩⟩
    rw [Nat.eq_zero_of_le_zero hn]
    simp [g,Complex.norm_exp,h]
  have grow : ∀ n, Growth n g := by
    intro n
    induction n with
    | zero => exact base
    | succ n ih =>
      have hfd : Growth n (fderiv ℝ g) := by
        rw [hd]
        exact ih.bilin (finite_growth hp n) (ContinuousLinearMap.lsmul ℝ ℂ)
      refine ⟨hg,fun m hm => ?_⟩
      cases m with
      | zero => exact base.2 _ le_rfl
      | succ m =>
        simpa only [norm_iteratedFDeriv_fderiv] using hfd.2 m (Nat.le_of_succ_le_succ hm)
  exact ⟨hg,fun n => (grow n).2 _ le_rfl⟩

theorem phase_temp (L M : X →L[ℝ] ℝ) :
    HasTemperateGrowth (fun z => phase (L z) (M z)) := by
  let f := fun z => Complex.I * ((L z * M z : ℝ) : ℂ)
  have e : (fun z => phase (L z) (M z)) = fun z => Complex.exp (f z) := by
    ext1 z
    rw [phase,real_inner_comm]; rfl
  rw [e]
  apply bounded_exp_temp
  · rw [show f = fun z => (L z * M z) • Complex.I by
        funext z; simp [f,Complex.real_smul,mul_comm]]
    exact temp_bilin (temp_mul L.hasTemperateGrowth M.hasTemperateGrowth)
      (HasTemperateGrowth.const Complex.I) (ContinuousLinearMap.lsmul ℝ ℝ)
  · intro x
    simp [f]

end
end OnePatch.Angular.Calculus.Realization
