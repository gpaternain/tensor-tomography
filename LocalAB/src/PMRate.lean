import PMDriftShift
import PMShift

/-! Uniform control of the rate for each individual phase and confinement
of its nonconstant part to a bounded slope ball. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6400

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p : ℝ × E → E → ℝ}

theorem CompactPhase.slope_differential (hp : CompactPhase p) :
    Continuous (fun z : (ℝ × E) × E => fderiv ℝ (p z.1) z.2) ∧
    HasCompactSupport (fun z : (ℝ × E) × E => fderiv ℝ (p z.1) z.2) := by
  obtain ⟨hs,c,hc⟩ := hp.unpacked
  have h : ContDiff ℝ ∞ (uncurry (fun z : (ℝ × E) × E => p z.1)) :=
    hs.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hd : ContDiff ℝ ∞ (fun z : (ℝ × E) × E => fderiv ℝ (p z.1) z.2) :=
    h.fderiv contDiff_snd (by simp)
  refine ⟨hd.continuous,hc.mono' ?_⟩
  rintro ⟨y,q⟩ hn
  by_contra he
  have h₀ := fderiv_of_not_mem_tsupport ℝ he
  have hh : fderiv ℝ ((fun z : (ℝ × E) × E => p z.1 z.2 - c) ∘
      (fun x : E => (y,x))) q = 0 := by
    have hf : DifferentiableAt ℝ (fun z : (ℝ × E) × E => p z.1 z.2 - c) (y,q) :=
      (hs.sub (contDiff_const (c := c))).differentiable (by simp) _
    have hg : DifferentiableAt ℝ (fun x : E => (y,x)) q :=
      ((differentiable_const y).prodMk differentiable_id) q
    rw [fderiv_comp q hf hg,h₀]
    rfl
  change fderiv ℝ (fun x => p y x - c) q = 0 at hh
  rw [fderiv_sub_const] at hh
  exact hn hh

theorem CompactPhase.rate_bound (hp : CompactPhase p)
    {c : ℝ × E → E → ℝ} {g : ℝ × E → E → E}
    (hc : Continuous (uncurry c)) (hg : Continuous (uncurry g)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y q, |driftPhase c g p y q| ≤ K := by
  obtain ⟨hs,r,hr⟩ := hp.unpacked
  have ht := (JetCompact.flow_of_constant (a := uncurry p) hs hr).neg
  simp only [uncurry,neg_neg] at ht
  obtain ⟨hd,hk⟩ := hp.slope_differential
  have hf : HasCompactSupport (fun z : (ℝ × E) × E =>
      fderiv ℝ (p z.1) z.2 (g z.1 z.2)) := by
    refine hk.mono ?_
    intro z hz
    exact fun he => hz (DFunLike.congr_fun (show fderiv ℝ (p z.1) z.2 = 0 from he) _)
  have he : HasCompactSupport (uncurry (driftPhase c g p)) :=
    ht.compact.add (hf.mul_left (f := uncurry c))
  have h : Continuous (uncurry (driftPhase c g p)) :=
    ht.smooth.continuous.add (hc.mul (hd.clm_apply hg))
  obtain ⟨K,hK⟩ := he.exists_bound_of_continuous h
  exact ⟨max 0 K,le_max_left _ _,fun y q => (hK (y,q)).trans (le_max_right _ _)⟩

variable [FiniteDimensional ℝ E]

theorem CompactPhase.support_ball (hp : CompactPhase p)
    (h : HasCompactSupport (fun z : (ℝ × E) × E => p z.1 z.2 + 10)) :
    ∃ R : ℝ, ∀ y q, q ∉ Metric.ball (0 : E) R →
      p y q = -10 ∧ slopeGradient p y q = 0 := by
  obtain ⟨R,hR⟩ := ((h.union hp.slope_differential.2).image continuous_snd).isBounded.subset_ball
    (0 : E)
  refine ⟨R,fun y q hq => ?_⟩
  have hz : p y q + 10 = 0 := by
    by_contra hn
    exact hq (hR ⟨(y,q),Or.inl (subset_closure hn),rfl⟩)
  have hd : fderiv ℝ (p y) q = 0 := by
    by_contra hn
    exact hq (hR ⟨(y,q),Or.inr (subset_closure hn),rfl⟩)
  refine ⟨eq_neg_of_add_eq_zero_left hz,?_⟩
  rw [← norm_eq_zero,slopeGradient_norm,hd,norm_zero]

end
end OnePatch.Angular.Calculus.Realization
