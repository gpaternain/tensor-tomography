import RCellRealProfiles

/-! One transverse Cauchy–Riemann derivative costs at most one
inverse imaginary width, even after a real base derivative. -/
namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter CoreNorm Concrete Recenter Metric Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] {a₀ c q T δ d B A M σ₀ K C₁ K₁ K₂ rank h L : ℝ}
    {E : ι → V}

variable {b : ℝ} {f P P₁ : Coef (Phase V)} {x v : Phase V}
  {s : Form (Phase V) ι} {β : ι → Phase V} {Λ : Set (Phase V)}

omit [Fintype ι] in
theorem cutoff_bar_jet (ha : RealAxes s β) (hb : 0 < b) (hb' : b ≤ 1)
    (hj : Jet univ {v : Phase V | ‖v‖ ≤ 1} 7 f K) (j : ι) :
    Jet univ (tang s) 1 (barCoef (s.U j) (β j) (pullCut b f)) (K/b) := by
  have hr := (pullCut_realJet (b := b) ha hj).deriv (tangU s j)
  have hi : Jet univ (tang s) 1 (dc (β j) (pullCut b f)) (b⁻¹*K) := by
    rw [imagPull b (ha.imag j).1]
    apply Jet.realScale _ _ (inv_nonneg.mpr hb.le)
    have hg := hj.deriv (show β j ∈ {v : Phase V | ‖v‖ ≤ 1} from (ha.imag j).2)
    apply Jet.of_succ hg.pos
    · exact fun x _ => hg.size (imagRescale b x) (mem_univ _)
    intro v hv
    rw [realPull b (ha.good _ hv).1]
    apply Jet.of_zero hg.pos
    intro x _
    exact (hg.deriv (show v ∈ {v : Phase V | ‖v‖ ≤ 1} from
      good_norm (ha.good _ hv))).size (imagRescale b x) (mem_univ _)
  apply ((((hr.lower (by decide : 1 ≤ 6)).scale (1/2:ℂ)).add
    (hi.scale (Complex.I/2))).mono)
  rw [norm_div,norm_div,norm_one,Complex.norm_I,Complex.norm_two,inv_mul_eq_div]
  have hh : K ≤ K / b := (le_div_iff₀ hb).mpr (mul_le_of_le_one_right hj.pos hb')
  linarith only [hh]

theorem cutoff_bar_support (hf : tsupport f.val ⊆ omega V c b 2)
    (he : ∀ x ∈ omega V c b 1, f.val x = 1) (v w : Phase V) :
    tsupport (barCoef v w f).val ⊆ omega V c b 2 \ omega V c b 1 := by
  change tsupport ((fun _ : Phase V => (1/2:ℂ)) • (dc v f).val +
    (fun _ : Phase V => Complex.I/2) • (dc w f).val) ⊆ _
  exact tsupport_add.trans (union_subset
    ((tsupport_smul_subset_right (fun _ : Phase V => (1/2:ℂ)) (dc v f).val).trans (cutoff_deriv_support hf he v))
    ((tsupport_smul_subset_right (fun _ : Phase V => Complex.I/2) (dc w f).val).trans (cutoff_deriv_support hf he w)))

omit [Fintype ι] in
theorem cutoff_bar_profile (ha : RealAxes s β) (hb : 0 < b) (hb' : b ≤ 1)
    (hf : tsupport (pullCut b f).val ⊆ omega V c b 2)
    (he : ∀ x ∈ omega V c b 1, (pullCut b f).val x = 1)
    (hj : Jet univ {v : Phase V | ‖v‖ ≤ 1} 7 f K)
    (hp : ∀ x ∈ omega V c b 2 \ omega V c b 1, P.val x = 1) :
    CRProfile s β Λ P (pullCut b f) 0 (K/b) := by
  have h := cutoff_bar_jet ha hb hb' hj
  constructor
  · intro j i hi x _
    exact cutoff_domination hp ((cutoff_iter_support s.T i).trans
      (cutoff_bar_support hf he (s.U j) (β j))) (h j).pos
      ((h j).iter (tangT s) (hi.trans (by decide)) x (mem_univ _))
  intro j i x _
  exact cutoff_domination hp ((partial_support _ (s.Z i)).trans
    (cutoff_bar_support hf he (s.U j) (β j))) (h j).pos
      (((h j).deriv (tangZ s i)).size x (mem_univ _))

variable [FiniteDimensional ℝ V]

/- All three cutoff bounds, including the constant K₁, can be fixed
before choosing the scale, frame, or the positive width b. -/
omit [Fintype ι] in
theorem cutoff_package (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ι : Type*) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b : ℝ, 0 < b → b ≤ 1 →
      ∀ (s : Form (Phase V) ι) (β : ι → Phase V) (Λ : Set (Phase V)), RealAxes s β →
      ∃ χ P P₁ : Coef (Phase V),
        tsupport χ.val ⊆ omega V c b 2 ∧
        (∀ x ∈ omega V c b 1, χ.val x = 1) ∧
        Function.support P.val ⊆ collar V c b ∧
        (∀ x ∈ collar V c b, ‖P.val x‖ ≤ 1) ∧
        Profile s Λ P χ K ∧
        Function.support P₁.val ⊆ closedOmega V c b (33/16) ∧
        (∀ x ∈ closedOmega V c b (33/16), ‖P₁.val x‖ ≤ 1) ∧
        FullProfile s Λ P₁ χ 6 K ∧ CRProfile s β Λ P χ 0 (K/b) := by
  obtain ⟨f,hf,ht,he⟩ := cutoff_reference V hc
  obtain ⟨K,hj⟩ := cell_fixed_jet hf 7
  refine ⟨K,hj.pos,?_⟩
  intro b hb hb' s β Λ ha
  obtain ⟨P,hP,hp,ep⟩ := cutoff_collar (V := V) hc hb
  obtain ⟨P₁,hP₁,hp₁,ep₁⟩ := exists_full_multiplier (V := V) hc hb
  have hs := pullCut_support hb ht
  have hu := pullCut_one hb he
  have hr := cutoff_profiles (Λ := Λ) hs hu (pullCut_realJet ha hj) ep ep₁
  exact ⟨pullCut b f,P,P₁,hs,hu,hP,hp,hr.1,hP₁,hp₁,hr.2,
    cutoff_bar_profile ha hb hb' hs hu hj ep⟩

end
end OnePatch.Physical.Geometry.Contour
