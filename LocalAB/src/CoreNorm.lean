import Lower
import TestL2
import BoxMass

/-!
Pointwise and integrated normalization on the actual test space.
The Hilbert sum of Z derivatives is weighted by δ. The large and
small support conditions do not affect these estimates.
-/
namespace OnePatch.CoreNorm
open Set Metric MeasureTheory Filter Real Concrete Lower Boxes
noncomputable section

variable {q c h A L δ M C B K : ℝ}
  {ι : Type*} [Fintype ι]

abbrev Vector (ι : Type*) := EuclideanSpace ℂ ι
abbrev Derivs (ι : Type*) := Tuple (Vector ι)
abbrev Data (ι : Type*) := Tuple (Derivs ι)

def vec (δ : ℝ) (z : ι → ℂ) : Vector ι :=
  (WithLp.equiv 2 _).symm (fun i => (δ:ℂ)*z i)

def trio (δ : ℝ) (w y : ℂ) (z : ι → ℂ) : Data ι := triple w y (vec δ z)

theorem trio_sq (δ : ℝ) (w y : ℂ) (z : ι → ℂ) :
    ‖trio δ w y z‖ ^ 2 = ‖w‖ ^ 2 + (‖y‖ ^ 2 + δ^2 * ∑ i, ‖z i‖ ^ 2) := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖w‖^2 + ‖(WithLp.equiv 2 _).symm (y,vec δ z)‖^2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.equiv_symm_fst,WithLp.equiv_symm_snd]
  rw [PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  change ‖(δ:ℂ)*z i‖^2 = _
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

section Norm
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure] {Ω : Set X}

def momentum (h : ℝ) (e : X) (u : Test μ Ω) := Cutoff.D (coord μ Ω e) h u

def graph (δ h : ℝ) (Y : X) (Z : ι → X) (w : Test μ Ω) (p : X) : Data ι :=
  trio δ (w.val p) ((momentum h Y w).val p) (fun i => (momentum h (Z i) w).val p)

def N (δ h : ℝ) (Y : X) (Z : ι → X) (w : Test μ Ω) : ℝ :=
  ‖w‖ + ‖momentum h Y w‖ + δ * Transverse.size (fun i => momentum h (Z i) w)

theorem N_nonneg (hd : 0 < δ) (Y : X) (Z : ι → X) (w : Test μ Ω) :
    0 ≤ N δ h Y Z w :=
  add_nonneg (by positivity) (mul_nonneg hd.le (Transverse.size_nonneg _))

theorem finite_sq (w : Test μ Ω) : Integrable (fun p => ‖w.val p‖^2) μ :=
  (memLp_two_iff_integrable_sq_norm (square_mem w).aestronglyMeasurable).mp (square_mem w)

/-- The total graph norm is controlled by the same normalization used
in the transverse commutator argument. -/
theorem graph_est (hd : 0 < δ) (Y : X) (Z : ι → X) (w : Test μ Ω) :
    Integrable (fun p => ‖graph δ h Y Z w p‖^2) μ ∧
    (∫ p, ‖graph δ h Y Z w p‖^2 ∂μ) ≤ (N δ h Y Z w)^2 := by
  let y := momentum h Y w
  let z := fun i => momentum h (Z i) w
  have hv : Integrable (fun p => ∑ i, ‖(z i).val p‖^2) μ :=
    integrable_finset_sum _ (fun i _ => finite_sq (z i))
  have hv' : (∫ p, ∑ i, ‖(z i).val p‖^2 ∂μ) = Transverse.size z ^2 := by
    rw [Transverse.size_sq,integral_finset_sum _ (fun i _ => finite_sq (z i))]
    simp_rw [norm_integral]
  have hv'' := hv.const_mul (δ^2)
  simp only [graph,trio_sq]
  refine ⟨(finite_sq w).add ((finite_sq y).add hv''),?_⟩
  have hh' : Integrable (fun p => ‖y.val p‖^2 + δ^2 * ∑ i, ‖(z i).val p‖^2) μ :=
    (finite_sq y).add hv''
  change (∫ p, ‖w.val p‖^2 + (‖y.val p‖^2 + δ^2 * ∑ i, ‖(z i).val p‖^2) ∂μ) ≤ _
  rw [integral_add (finite_sq w) hh',integral_add (finite_sq y) hv'',
      integral_const_mul,hv',← norm_integral,← norm_integral]
  change ‖w‖^2 + (‖y‖^2 + δ^2 * Transverse.size z ^ 2) ≤
      (‖w‖ + ‖y‖ + δ * Transverse.size z)^2
  have hz := mul_nonneg hd.le (Transverse.size_nonneg z)
  nlinarith only [mul_nonneg (norm_nonneg w) (norm_nonneg y),
    mul_nonneg (norm_nonneg w) hz, mul_nonneg (norm_nonneg y) hz]

def D (h : ℝ) (e : X) (u : X → ℂ) (x : X) := (-Complex.I * (h:ℂ)) * partialD e u x

def jets (δ h : ℝ) (Y : X) (Z : ι → X) (k : Coef X) (p : X) : Data ι :=
  trio δ (k.val p) (D h Y k.val p) (fun j => D h (Z j) k.val p)

def correction (δ A : ℝ) (Y : X) (Z : ι → X) (φ : Coef X) (x : X) : Derivs ι :=
  (WithLp.equiv 2 _).symm (Complex.I * (A:ℂ) * partialD Y φ.val x,
    vec δ (fun j => Complex.I * (A:ℂ) * partialD (Z j) φ.val x))

theorem deriv_at {p : X} {k φ : Coef X} {w : Test μ Ω}
    (hA : A = h*L) (he : w.val =ᶠ[nhds p] (weight L φ * k : Coef X).val)
    (e : X) :
    (momentum h e w).val p =
      (weight L φ).val p * D h e k.val p +
        w.val p * (Complex.I * (A:ℂ) * partialD e φ.val p) := by
  change (-Complex.I * (h:ℂ)) * fderiv ℝ w.val p e = _
  have he' := he.eq_of_nhds
  rw [he.fderiv_eq,he']
  change (-Complex.I * (h:ℂ)) * partialD e ((weight L φ).val * k.val) p =
    (weight L φ).val p * _ + ((weight L φ).val p * k.val p) * _
  rw [partial_mul (coeff_smooth _) (coeff_smooth _) e]
  have hd := congrArg (fun a : Coef X => a.val p) (dc_weight L φ e)
  change partialD e (weight L φ).val p =
    -(L:ℂ) * (partialD e φ.val p * (weight L φ).val p) at hd
  simp only [Pi.add_apply,Pi.mul_apply,hd,D,hA,Complex.ofReal_mul]
  ring

theorem match_core {p : X} {k φ : Coef X} {w : Test μ Ω} {Y : X} {Z : ι → X}
    {t : ℂ} {b e : ℝ} (hA : A = h*L)
    (he : w.val =ᶠ[nhds p] (weight L φ * k : Coef X).val)
    (hφ : φ.val p = ((t.re + q*(e-b^2) + q*c^2*(b/(δ*A))^2 : ℝ) : ℂ))
    (he₀ : e ≤ 5*(c/100)^2) (hK : ‖correction δ A Y Z φ p‖ ≤ K) :
    Match q c L δ A b K (Complex.exp (-(L:ℂ)*t) • jets δ h Y Z k p)
      (graph δ h Y Z w p) := by
  have hw : (weight L φ).val p =
      (exp (-L * (t.re + q*(e-b^2) + q*c^2*(b/(δ*A))^2)) : ℂ) := by
    simp only [weight,hφ,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
  refine ⟨e,t,jets δ h Y Z k p,correction δ A Y Z φ p,he₀,hK,rfl,?_,?_⟩
  · rw [← hw]
    exact he.eq_of_nhds
  rw [← hw]
  apply (WithLp.equiv 2 (ℂ × Vector ι)).injective
  apply Prod.ext
  · exact deriv_at hA he Y
  · apply (WithLp.equiv 2 (ι → ℂ)).injective
    funext i
    change (δ:ℂ) * (momentum h (Z i) w).val p =
      (weight L φ).val p * ((δ:ℂ) * D h (Z i) k.val p) +
      w.val p * ((δ:ℂ) * (Complex.I * (A:ℂ) * partialD (Z i) φ.val p))
    rw [deriv_at hA he]
    ring

end Norm

section Selected
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Λ : Set (Phase V)}
  (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]

/-- Restrict the same holomorphic family used in the upper collar
estimate to the core. Input assumptions concern untranslated integrals
on the two real boxes and a pointwise cap on the complex box. -/
theorem on_core {d : ℝ} (hc : 0 < c) (hh : h ≤ c)
    (F : Phase V → Data ι) (hol : BoxMass.regular F c)
    (hf : IntegrableOn (fun x => ‖F (x,0)‖^2) (Q V (6*c)) μ)
    (hr : (∫ x in Q V (6*c), ‖F (x,0)‖^2 ∂μ) ≤ (B*M)^2)
    (hcore : (M/2)^2 ≤ ∫ x in Q V (c/100), ‖F (x,0)‖^2 ∂μ)
    (hK : K^2 * μ.real (closedQ V (3*c)) ≤ (B*M*exp (d/h))^2)
    (hcap : ∀ u : V, ‖u‖ ≤ 1 → ∀ z ∈ closedBall (0:ℂ) c,
      ∀ x ∈ closedQ V (3*c), ‖BoxMass.line F u z x‖ ≤ K)
    (β : V) (hb : ‖β‖ ≤ h) :
    Line μ c d B h M β (fun x : closedQ V (c/100) => F (x.val,β)) := by
  have hsmall : c/100 ≤ 3*c := by linarith
  have hinc : closedQ V (c/100) ⊆ closedQ V (3*c) := closedBall_subset_closedBall hsmall
  let S := closedQ V (c/100)
  let T := closedQ V (3*c)
  let i : S → T := fun x => ⟨x.val,hinc x.property⟩
  let J : ℂ × S → ℂ × T := fun p => (p.1,i p.2)
  have hJ : Continuous J :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  obtain ⟨u,hu,hβ⟩ := BoxMass.direction β
  obtain ⟨U,G,hU,hsub,hline,hG,hder⟩ := hol u hu
  let f : ℂ × S → Data ι := fun p => BoxMass.line F u p.1 p.2.val
  have hmaps : MapsTo J (U ×ˢ univ) (U ×ˢ univ) := fun _ hp => ⟨hp.1,mem_univ _⟩
  have hf₁ : ContinuousOn f (U ×ˢ univ) := hline.comp hJ.continuousOn hmaps
  have hg₁ : ContinuousOn (G ∘ J) (U ×ˢ univ) := hG.comp hJ.continuousOn hmaps
  let f' := Translate.pack f hf₁
  let g' := Translate.pack (G ∘ J) hg₁
  refine ⟨U,f',g',hU,hsub,?_,?_,?_,?_,?_,?_⟩
  · intro z hz x
    rw [show g' z x = G (z,i x) from Translate.pack_apply hg₁ hz x]
    apply (hder z hz (i x)).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hz] with v hv
    exact Translate.pack_apply hf₁ hv _
  · exact hg₁.congr (fun _ hp => Translate.pack_apply hg₁ hp.1 _)
  · apply real_diameter μ hc hsmall u hu (fun x => F (x,0)) hf hr (fun z x => f' z x)
    intro y hy x
    have hy' : (y:ℂ) ∈ U := hsub (by
      rwa [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs])
    rw [show f' y x = f (y,x) from Translate.pack_apply hf₁ hy' x]
    simp only [f,BoxMass.line,Complex.ofReal_re,Complex.ofReal_im,zero_smul]
  · apply complex_bound μ (compact_Q _) (fun z x => f' z x) (K := K)
    · apply le_trans _ hK
      exact mul_le_mul_of_nonneg_left
        (measureReal_mono hinc (compact_Q _).measure_lt_top.ne) (sq_nonneg _)
    · intro z hz x
      rw [show f' z x = f (z,x) from Translate.pack_apply hf₁ (hsub hz) x]
      exact hcap u hu z hz x.val (hinc x.property)
  · have hzero : (0:ℂ) ∈ U := hsub (mem_closedBall_self hc.le)
    have hiden (x : S) : f' 0 x = F (x.val,0) := by
      rw [show f' 0 x = f (0,x) from Translate.pack_apply hf₁ hzero x]
      simp only [f,BoxMass.line,Complex.zero_re,Complex.zero_im,zero_smul]
      rw [show shift (0:ℝ) (0:V) = 0 from rfl,add_zero]
    have hEq : (fun x : S => ‖f' 0 x‖^2) = (fun x : S => ‖F (x.val,0)‖^2) := by
      funext x
      rw [hiden]
    change (M/2)^2 ≤ (∫ x : S, ‖f' 0 x‖^2 ∂μ.comap Subtype.val)
    rw [hEq, integral_subtype_comap (compact_Q (c/100)).measurableSet (fun x => ‖F (x,0)‖^2)]
    have hi : closedQ V (c/100) ⊆ Q V (6*c) :=
      closedBall_subset_ball (by linarith)
    exact hcore.trans (setIntegral_mono_set (hf.mono_set hi)
      (Eventually.of_forall (fun _ => sq_nonneg _)) (Eventually.of_forall
        (fun _ hx => ball_subset_closedBall hx)))
  · intro x
    let z₀ := Complex.I * (‖β‖:ℂ)
    have hz : z₀ ∈ U := hsub (by
      rw [mem_closedBall,dist_zero_right,show z₀ = _ from rfl,norm_mul,Complex.norm_I,
        one_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
      exact hb.trans hh)
    rw [show f' (Complex.I*(‖β‖:ℂ)) x = f (z₀,x) from Translate.pack_apply hf₁ hz x]
    simp only [f,BoxMass.line,z₀,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,one_mul,zero_add,
      sub_zero,zero_smul,hβ]
    rw [show shift (0:ℝ) (0:V) = 0 from rfl,add_zero]

/-- The unpenalized holomorphic tuple. W₀ denotes r² / D₀(B)⁴.
We only require holomorphy near the relevant boxes. -/
def initial (δ h L : ℝ) (Y : Phase V) (Z : ι → Phase V)
    (k : Coef (Phase V)) (W₀ : Phase V → ℂ) (p : Phase V) : Data ι :=
  Complex.exp (-(L:ℂ)*W₀ p) • jets δ h Y Z k p

/-- Lower bound on the concrete denominator, in the same scaled measure
as the upper collar estimate. No bound on a translated integral, on
the localization error or on the denominator itself is assumed.
The cutoff need only agree with the weight on the open inner cell. -/
theorem selected (hq : 0 < q) (hc : 0 < c) (hδ : 0 < δ)
    (hC : 0 ≤ C) (hB : 0 < B) (K : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {h A M R : ℝ} (hh : 0 < h), h ≤ c → A = h*L → 0 < M →
      letI := BoxMass.scaled_haar μ ν hh
      ∀ {Λ : Set (Phase V)} (Y : Phase V) (Z : ι → Phase V) (k φ : Coef (Phase V)) (W₀ : Phase V → ℂ)
        (w : Test (BoxMass.scaled μ ν h) Λ),
      let F := initial δ h L Y Z k W₀
      BoxMass.regular F c →
      IntegrableOn (fun x => ‖F (x,0)‖^2) (Q V (6*c)) μ →
      (∫ x in Q V (6*c), ‖F (x,0)‖^2 ∂μ) ≤ (B*M)^2 →
      (M/2)^2 ≤ (∫ x in Q V (c/100), ‖F (x,0)‖^2 ∂μ) →
      R^2 * μ.real (closedQ V (3*c)) ≤ (B*M*exp (C/h))^2 →
      (∀ u : V, ‖u‖ ≤ 1 → ∀ z ∈ closedBall (0:ℂ) c,
        ∀ x ∈ closedQ V (3*c), ‖BoxMass.line F u z x‖ ≤ R) →
      EqOn w.val (weight L φ * k : Coef (Phase V)).val (omega V c (δ*A) 1) →
      (∀ p ∈ omega V c (δ*A) 1, φ.val p =
        (((W₀ p).re + q*(energy p.1-‖p.2‖^2) + q*c^2*(‖p.2‖/(δ*A))^2 : ℝ) : ℂ)) →
      (∀ p ∈ omega V c (δ*A) 1, ‖correction δ A Y Z φ p‖ ≤ K) →
      0 < N δ h Y Z w ∧ M * exp (-Collars.rate q c * L) ≤ N δ h Y Z w := by
  let S := closedQ V (c/100)
  letI : CompactSpace ↥S := isCompact_iff_compactSpace.mp (compact_Q _)
  letI := subvolume (s := S) μ (compact_Q _)
  filter_upwards [Lower.normalized (ν := μ) (E := Derivs ι) ν hq hc hδ hC hB
    (show MeasurableSet S from (compact_Q _).measurableSet) K] with L hl
  intro h A M R hh hs ha hm
  letI := BoxMass.scaled_haar μ ν hh
  intro Λ Y Z k φ W₀ w F hol hi hw hc₀ hr hcap he hφ hK
  have hg := graph_est (h := h) hδ Y Z w
  refine hl hh hs ha hm (N_nonneg hδ Y Z w)
    (fun β x => F (x.val,β)) (graph δ h Y Z w)
    (on_core μ hc hs F hol hi hw hc₀ hr hcap) ?_ ?_ ?_
  · intro β hb x
    have hp : (x.val,β) ∈ omega V c (δ*A) 1 := by
      constructor
      · exact closedBall_subset_ball (by linarith : c/100 < 1*c) x.property
      · simpa only [mem_ball,dist_zero_right,one_mul] using hb
    have ho : IsOpen (omega V c (δ*A) 1) := isOpen_ball.prod isOpen_ball
    exact match_core ha (he.eventuallyEq_of_mem (ho.mem_nhds hp)) (hφ _ hp)
      (energy_upper x.property) (hK _ hp)
  · exact (integrable_smul_measure
      (ENNReal.ofReal_pos.mpr (by positivity : 0 < (h^Module.finrank ℝ V)⁻¹)).ne'
      ENNReal.ofReal_ne_top).mp hg.1
  · have hg' := BoxMass.scaled_integral μ ν hh univ (fun p => ‖graph δ h Y Z w p‖^2)
    rw [Measure.restrict_univ,Measure.restrict_univ] at hg'
    exact hg'.symm.trans_le hg.2


end Selected
end
end OnePatch.CoreNorm
