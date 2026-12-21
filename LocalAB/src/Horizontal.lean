import SliceBound

/-! Smoothness of the partial Fourier transform. The time projection of
the support is compact and common to all parameters. A compact parameter
ball then gives a bound for every differentiation under the integral. -/
namespace OnePatch.Physical.Geometry.Frequency
open Gaussian MeasureTheory Metric Filter Set
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

section Compact
universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : Set ℝ} {F : E × ℝ → W}

/-- Integral with a fixed compact time domain. -/
def compactInt (K : Set ℝ) (F : E × ℝ → W) (x : E) :=
  ∫ t in K, F (x,t)

/-- Parameter derivative of the integrand. -/
def xDer (F : E × ℝ → W) (p : E × ℝ) :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ)

omit [FiniteDimensional ℝ E] in
theorem xDer_smooth (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (xDer F) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_comp contDiff_const

theorem compactInt_deriv (hk : IsCompact K) (hf : ContDiff ℝ ∞ F) (x : E) :
    HasFDerivAt (compactInt K F) (compactInt K (xDer F) x) x := by
  have hd := (xDer_smooth hf).continuous
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod hk).exists_bound_of_continuousOn
    hd.continuousOn
  have hp (y : E) : Continuous (fun t : ℝ => (y,t)) :=
    continuous_const.prodMk continuous_id
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => F (y,t)) (F' := fun y t => xDer F (y,t))
    (μ := volume.restrict K) (bound := fun _ => C) zero_lt_one
  · exact Eventually.of_forall fun y => (hf.continuous.comp (hp y)).aestronglyMeasurable
  · exact (hf.continuous.comp (hp x)).continuousOn.integrableOn_compact hk
  · exact (hd.comp (hp x)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hk.measurableSet] with t ht
    exact fun y hy => hC (y,t) ⟨ball_subset_closedBall hy,ht⟩
  · exact integrableOn_const.mpr (Or.inr hk.measure_lt_top)
  · exact Eventually.of_forall fun t y _ =>
      ((contDiff_infty_iff_fderiv.mp hf).1 (y,t)).hasFDerivAt.comp y
        (hasFDerivAt_prodMk_left y t)

private theorem smooth_aux {W : Type (max u v)} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : E × ℝ → W} (hk : IsCompact K) (hf : ContDiff ℝ ∞ F) (n : ℕ) :
    ContDiff ℝ n (compactInt K F) := by
  induction n generalizing W with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (compactInt_deriv hk hf x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (compactInt_deriv hk hf x).differentiableAt,
      fun h => by simp at h, ?_⟩
    have hd : fderiv ℝ (compactInt K F) = compactInt K (xDer F) :=
      funext fun x => (compactInt_deriv hk hf x).fderiv
    rw [hd]
    exact ih (xDer_smooth hf)

theorem compactInt_smooth (hk : IsCompact K) (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (compactInt K F) := by
  apply contDiff_infty_iff_fderiv.mpr
  have he : fderiv ℝ (compactInt K F) = compactInt K (xDer F) :=
    funext fun x => (compactInt_deriv hk hf x).fderiv
  refine ⟨fun x => (compactInt_deriv hk hf x).differentiableAt,?_⟩
  rw [he,contDiff_infty]
  exact smooth_aux hk (xDer_smooth hf)

theorem compactInt_apply [CompleteSpace W] (hk : IsCompact K) (hf : ContDiff ℝ ∞ F)
    (x v : E) :
    fderiv ℝ (compactInt K F) x v = ∫ t in K, fderiv ℝ F (x,t) (v,0) := by
  have h : Continuous (fun t : ℝ => xDer F (x,t)) :=
    (xDer_smooth hf).continuous.comp (continuous_const.prodMk continuous_id)
  rw [(compactInt_deriv hk hf x).fderiv,compactInt,
    ContinuousLinearMap.integral_apply (h.continuousOn.integrableOn_compact hk)]
  rfl

end Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set E} {f : E × ℝ → ℂ}

def hat (f : E × ℝ → ℂ) (x : E) (η : ℝ) := Gaussian.test (fun t => f (x,t)) η

theorem horizontal_test (hf : Transport.Test (O ×ˢ univ) f) (v : E) :
    Transport.Test (O ×ˢ univ) (fun p => fderiv ℝ f p (v,0)) := by
  obtain ⟨hd,K,hsub,hK,hz⟩ := hf
  refine ⟨(contDiff_infty_iff_fderiv.mp hd).2.clm_apply contDiff_const,K,hsub,hK,?_⟩
  have h : Transport.Test K f := ⟨hd,K,Subset.rfl,hK,hz⟩
  intro p hp
  change fderiv ℝ f p (v,0) = 0
  rw [h.deriv_zero hp]
  rfl

variable [FiniteDimensional ℝ E]

theorem horizontal (hf : Transport.Test (O ×ˢ univ) f) (x : E) (η : ℝ) (v : E) :
    fderiv ℝ (fun y => hat f y η) x v =
      hat (fun p => fderiv ℝ f p (v,0)) x η := by
  obtain ⟨K,hsub,hK,hz⟩ := hf.2
  let J := Prod.snd '' K
  have hj : IsCompact J := hK.image continuous_snd
  let F := fun p : E × ℝ => phase p.2 η * f p
  have hs : ContDiff ℝ ∞ F := by
    apply ContDiff.mul _ hf.1
    exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).mul
      contDiff_const).cexp
  have e : (fun y => hat f y η) = compactInt J F := by
    funext y
    apply Eq.symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    change phase t η * f (y,t) = 0
    rw [hz (y,t) (fun h => ht ⟨_,h,rfl⟩),mul_zero]
  rw [e,compactInt_apply hj hs]
  have hd (t : ℝ) : fderiv ℝ F (x,t) (v,0) = phase t η * fderiv ℝ f (x,t) (v,0) := by
    have h := hasFDerivAt_prodMk_left (𝕜 := ℝ) x t
    have h₁ := ((contDiff_infty_iff_fderiv.mp hs).1 (x,t)).hasFDerivAt.comp x h
    have h₂ := (((contDiff_infty_iff_fderiv.mp hf.1).1 (x,t)).hasFDerivAt.comp x h).const_mul
      (phase t η)
    exact congrArg (fun L : E →L[ℝ] ℂ => L v) (h₁.unique h₂)
  simp_rw [hd]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have h : Transport.Test K f := ⟨hf.1,K,Subset.rfl,hK,hz⟩
  rw [h.deriv_zero (x := (x,t)) (fun hp => ht ⟨_,hp,rfl⟩)]
  simp

theorem hat_smooth (hf : Transport.Test (O ×ˢ univ) f) :
    ContDiff ℝ ∞ (fun p : E × ℝ => hat f p.1 p.2) := by
  obtain ⟨K,_,hK,hz⟩ := hf.2
  let J := Prod.snd '' K
  let F := fun p : (E × ℝ) × ℝ => phase p.2 p.1.2 * f (p.1.1,p.2)
  have hs : ContDiff ℝ ∞ F := by
    apply ContDiff.mul _ (hf.1.comp (contDiff_fst.fst.prodMk contDiff_snd))
    exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).mul
      (Complex.ofRealCLM.contDiff.comp contDiff_fst.snd)).cexp
  have e : (fun p : E × ℝ => hat f p.1 p.2) = compactInt J F := by
    funext p
    apply Eq.symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    change phase t p.2 * f (p.1,t) = 0
    rw [hz (p.1,t) (fun h => ht ⟨_,h,rfl⟩),mul_zero]
  rw [e]
  exact compactInt_smooth (hK.image continuous_snd) hs

end
end OnePatch.Physical.Geometry.Frequency
