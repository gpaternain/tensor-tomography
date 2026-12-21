import SlopeMass

/-! Full-box control by the norm of the localized test. On the open
inner box the test and the uncut field agree with their derivatives.
The remaining integral is bounded by the outer mass estimate. -/
namespace OnePatch.Concrete
open Set MeasureTheory Metric Boxes Filter CoreNorm
noncomputable section

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {c q A₀ δ d B J h A L M b z : ℝ} {Λ Ω : Set (Phase V)}
  {ρ : Measure (Phase V)} [ρ.IsAddHaarMeasure]

theorem full_box (hc : 0 < c) (hb : 0 < b) (hm : 0 ≤ M)
    (hsmall : M*Real.exp (-5*Collars.rate q c*L) ≤ z)
    {u : Test ρ Λ} {w : Test ρ Ω} (hw : ‖w‖ ≤ z)
    (he : EqOn u.val w.val (omega V c b 1)) (ho : smallOn ρ c b q L M u.val) :
    (∫ x in omega V c b 3, ‖u.val x‖^2 ∂ρ) ≤ (2*z)^2 := by
  have hm₀ (a : ℝ) : MeasurableSet (omega V c b a) :=
    (isOpen_ball.prod isOpen_ball).measurableSet
  have hi : omega V c b (3/4) ⊆ omega V c b 1 :=
    prod_mono (ball_subset_ball (by linarith)) (ball_subset_ball (by linarith))
  have hbound : (∫ x in omega V c b 3 ∩ omega V c b (3/4), ‖u.val x‖^2 ∂ρ) ≤ z^2 := by
    apply le_trans _ (pow_le_pow_left₀ (norm_nonneg _) hw 2)
    rw [norm_integral]
    apply le_trans _ (setIntegral_le_integral
      (s := omega V c b 3 ∩ omega V c b (3/4)) (finite_sq w)
      (Eventually.of_forall (fun _ => sq_nonneg _)))
    apply le_of_eq
    apply setIntegral_congr_fun ((hm₀ _).inter (hm₀ _))
    intro x hx
    exact congrArg (fun t : ℂ => ‖t‖^2) (he (hi hx.2))
  have hs : (∫ x in outer V c b, ‖u.val x‖^2 ∂ρ) ≤ z^2 :=
    ho.trans (pow_le_pow_left₀ (by positivity) hsmall 2)
  rw [← integral_inter_add_diff (hm₀ (3/4)) (finite_sq u).integrableOn]
  exact (add_le_add hbound hs).trans (by nlinarith [sq_nonneg z])

theorem full_identity {v : Test ρ Λ} {w : Test ρ Ω}
    (he : EqOn v.val w.val (omega V c b 1)) (e : Phase V) :
    EqOn (CoreNorm.momentum h e v).val (CoreNorm.momentum h e w).val (omega V c b 1) := by
  intro x hx
  have ho : IsOpen (omega V c b 1) := isOpen_ball.prod isOpen_ball
  have hf := (he.eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
  change (-Complex.I * (h:ℂ)) * fderiv ℝ v.val x e =
    (-Complex.I * (h:ℂ)) * fderiv ℝ w.val x e
  rw [hf]

theorem jet_norms (hδ : 0 < δ) (h : ℝ) (Y : Phase V) (Z : ι → Phase V) (w : Test ρ Ω) :
    let n := N δ h Y Z w
    ‖w‖ ≤ n ∧ ‖CoreNorm.momentum h Y w‖ ≤ n ∧
      ∀ i, ‖(δ:ℂ) • CoreNorm.momentum h (Z i) w‖ ≤ n := by
  let y := CoreNorm.momentum h Y w
  let t i := CoreNorm.momentum h (Z i) w
  have hn := mul_nonneg hδ.le (Transverse.size_nonneg t)
  change ‖w‖ ≤ ‖w‖ + ‖y‖ + δ*Transverse.size t ∧ ‖y‖ ≤ ‖w‖ + ‖y‖ + δ*Transverse.size t ∧
    ∀ i, ‖(δ:ℂ) • t i‖ ≤ ‖w‖ + ‖y‖ + δ*Transverse.size t
  refine ⟨by linarith [norm_nonneg y],by linarith [norm_nonneg w],?_⟩
  intro i
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hδ.le]
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  apply mul_le_mul_of_nonneg_left _ hδ.le
  apply (sq_le_sq₀ (norm_nonneg _) (Transverse.size_nonneg _)).mp
  rw [Transverse.size_sq]
  exact Finset.single_le_sum (f := fun j => ‖t j‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

variable (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]

set_option maxHeartbeats 1200000 in
theorem full_masses (p : Parameters c q A₀ δ d B J) :
    ∀ᶠ L : ℝ in atTop, ∀ {h A M : ℝ} (hh : 0 < h), h ≤ c → A = h*L → A ≤ A₀ → 0 < M →
    letI := BoxMass.scaled_haar μ ν hh
    ∀ (Λ : Set (Phase V)) (s : Form (Phase V) ι) {Ω : Set (Phase V)} (_e : Ω ⊆ Λ) (k : Test (BoxMass.scaled μ ν h) Λ)
      (φ χ : Coef (Phase V)) (hχ : tsupport χ.val ⊆ Ω) (W₀ : Phase V → ℂ),
      Selection μ c δ d B A h M (initial δ h L s.Y s.Z (raw k) W₀) →
      PhaseBounds c q δ A J s φ W₀ →
      (∀ x ∈ omega V c (δ*A) 1, χ.val x = 1) →
      let w := localized φ χ hχ L k
      let v := mult (BoxMass.scaled μ ν h) Λ (weight L φ) k
      let z := N δ h s.Y s.Z w
      (∫ x in omega V c (δ*A) 3, ‖v.val x‖^2 ∂BoxMass.scaled μ ν h) ≤ (2*z)^2 ∧
      (∫ x in omega V c (δ*A) 3, ‖(CoreNorm.momentum h s.Y v).val x‖^2
        ∂BoxMass.scaled μ ν h) ≤ (2*z)^2 ∧
      ∀ i, (∫ x in omega V c (δ*A) 3, ‖((δ:ℂ) • CoreNorm.momentum h (s.Z i) v).val x‖^2
        ∂BoxMass.scaled μ ν h) ≤ (2*z)^2 := by
  filter_upwards [masses (ι := ι) μ ν p, slope_masses (ι := ι) μ ν p, eventually_gt_atTop (0 : ℝ)]
    with L hm hz hL
  intro h A M hh hs ha hA hM
  letI := BoxMass.scaled_haar μ ν hh
  intro Λ s Ω e k φ χ hχ W₀ a g hinner w v z
  obtain ⟨_,hlow,hu,hy⟩ := hm hh hs ha hA hM Λ s e k φ χ hχ W₀ a g hinner
  have hZ := hz hh hs ha hA hM Λ s k φ W₀ a g
  have hb : 0 < δ*A := mul_pos p.delta (ha.symm ▸ mul_pos hh hL)
  have he : EqOn v.val w.val (omega V c (δ*A) 1) := by
    intro x hx
    change (weight L φ).val x * k.val x = (weight L φ).val x * (χ.val x * k.val x)
    rw [hinner x hx,one_mul]
  have hl : M*Real.exp (-5*Collars.rate q c*L) ≤ z := by
    apply le_trans _ hlow
    apply mul_le_mul_of_nonneg_left _ hM.le
    rw [Real.exp_le_exp]
    nlinarith only [mul_pos (Collars.rate_pos p.qpos p.cpos) hL]
  obtain ⟨nw,ny,nz⟩ := jet_norms p.delta h s.Y s.Z w
  refine ⟨full_box p.cpos hb hM.le hl nw he hu,
    full_box p.cpos hb hM.le hl ny (full_identity he s.Y) hy,?_⟩
  intro i
  refine full_box p.cpos hb hM.le hl (nz i) ?_ (hZ i)
  intro x hx
  exact congrArg (fun t : ℂ => (δ:ℂ)*t) (full_identity (h := h) he (s.Z i) hx)

end
end OnePatch.Concrete
