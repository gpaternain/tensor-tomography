import TestDecay
import TimeTest

/-! Rapid decrease of the one-dimensional Fourier transform, uniformly
in the transverse variable. The compact projected time support is common
to all slices of each test. -/
namespace OnePatch.Physical.Geometry
open Gaussian MeasureTheory Filter Set
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set E} {f : E × ℝ → ℂ}

theorem slice_vertical (hf : Transport.Test (O ×ˢ univ) f) :
    Transport.Test (O ×ˢ univ) (fun p => deriv (fun t => f (p.1,t)) p.2) := by
  have hd := contDiff_infty_iff_fderiv.mp hf.1
  have he : (fun p : E × ℝ => deriv (fun t => f (p.1,t)) p.2) =
      (fun p => fderiv ℝ f p (0,1)) := by
    funext p
    have h : HasDerivAt (fun t => (p.1,t)) (0,1) p.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' p.2)
    exact ((hd.1 p).hasFDerivAt.comp_hasDerivAt p.2 h).deriv
  rw [he]
  obtain ⟨hf,K,hsub,hK,hz⟩ := hf
  refine ⟨hd.2.clm_apply contDiff_const,K,hsub,hK,?_⟩
  have h : Transport.Test K f := ⟨hf,K,Subset.rfl,hK,hz⟩
  intro p hp
  change fderiv ℝ f p (0,1) = 0
  rw [h.deriv_zero hp]
  rfl

theorem slice_uniform (hf : Transport.Test (O ×ˢ univ) f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x η, ‖test (fun t => f (x,t)) η‖ ≤ C := by
  obtain ⟨M,hM⟩ := hf.1.continuous.bounded_above_of_compact_support hf.compact
  obtain ⟨K,_,hK,hz⟩ := hf.2
  let J := Prod.snd '' K
  have hJ : IsCompact J := hK.image continuous_snd
  let g := J.indicator (fun _ : ℝ => |M|)
  have hg : Integrable g :=
    (integrableOn_const.mpr (Or.inr hJ.measure_lt_top)).integrable_indicator hJ.measurableSet
  have hn : ∀ t, 0 ≤ g t := fun t => indicator_nonneg (fun _ _ => abs_nonneg _) t
  refine ⟨∫ t, g t,integral_nonneg hn,?_⟩
  intro x η
  have h := slice_test hf x
  refine (norm_integral_le_integral_norm _).trans ?_
  have hp : Continuous (fun t => phase t η) := by unfold phase; fun_prop
  have hi := (hp.mul h.1.continuous).integrable_of_hasCompactSupport
    (μ := volume) h.compact.mul_left
  apply integral_mono hi.norm hg
  intro t
  change ‖phase t η * f (x,t)‖ ≤ g t
  by_cases ht : t ∈ J
  · have he : ‖phase t η‖ = 1 := by
      rw [phase,Complex.norm_exp]
      simp [Complex.mul_re,Complex.mul_im]
    rw [norm_mul,he,one_mul,show g t = |M| from indicator_of_mem ht _]
    exact (hM _).trans (le_abs_self _)
  · rw [hz (x,t) (fun hx => ht ⟨(x,t),hx,rfl⟩),mul_zero,norm_zero]
    exact hn _

theorem slice_polynomial (n : ℕ) (hf : Transport.Test (O ×ˢ univ) f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x η, (1+|η|)^n * ‖test (fun t => f (x,t)) η‖ ≤ C := by
  induction n generalizing f with
  | zero => simpa only [pow_zero,one_mul] using slice_uniform hf
  | succ n ih =>
    obtain ⟨C,hC,H⟩ := ih hf
    obtain ⟨D,hD,G⟩ := ih (slice_vertical hf)
    refine ⟨C+D,add_nonneg hC hD,?_⟩
    intro x η
    have g := G x η
    have h := slice_test hf x
    change (1+|η|)^n * ‖test (deriv (fun t => f (x,t))) η‖ ≤ D at g
    rw [test_derivative h.1 h.compact,norm_neg,norm_mul,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs] at g
    rw [pow_succ]
    linarith only [H x η,g]

theorem slice_decay (k : ℕ) (hf : Transport.Test (O ×ˢ Set.univ) f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x η, ‖Gaussian.test (fun t => f (x,t)) η‖ ≤
      C * Dyadic.weight k η / (1+|η|) := by
  obtain ⟨C,hC,h⟩ := slice_polynomial (k+2) hf
  refine ⟨C,hC,?_⟩
  intro x η
  rw [Dyadic.weight,← div_eq_mul_inv,div_div,le_div_iff₀ (by positivity),mul_comm]
  simpa only [pow_succ _ (k+1)] using h x η

theorem slice_meas [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hf : Transport.Test (O ×ˢ Set.univ) f) :
    StronglyMeasurable (fun p : E × ℝ => Gaussian.test (fun t => f (p.1,t)) p.2) := by
  have ht := hf.1.continuous
  have hc : Continuous (fun p : (E × ℝ) × ℝ => phase p.2 p.1.2 * f (p.1.1,p.2)) := by
    unfold phase
    fun_prop
  exact hc.stronglyMeasurable.integral_prod_right'

end
end OnePatch.Physical.Geometry
