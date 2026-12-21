import Upper

/-! From the concrete cutoff theorem to normalized data. Both residual
constants can be fixed at one by moving out the threshold. The uniform
constant for first nonradial derivatives only uses the physical radius,
the upper bound on A, the fixed exponential growth rate, and the profile. -/
namespace OnePatch.Physical
open Set MeasureTheory Boxes Filter CoreNorm Concrete
noncomputable section

variable {ι : Type*} [Fintype ι] {K c A₀ T : ℝ}

def jetSum (ι : Type*) [Fintype ι] (K c A₀ T : ℝ) :=
  1 + ∑ j ∈ Finset.range 7, |jetCost ι j K c A₀ T|

theorem jetSum_one (ι : Type*) [Fintype ι] (K c A₀ T : ℝ) : 1 ≤ jetSum ι K c A₀ T :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem jetCost_le (ι : Type*) [Fintype ι] {j : ℕ} (hj : j ≤ 6) :
    jetCost ι j K c A₀ T ≤ jetSum ι K c A₀ T := by
  apply (le_abs_self _).trans
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  exact Finset.single_le_sum (f := fun n => |jetCost ι n K c A₀ T|)
    (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))

omit [Fintype ι] in
theorem profile_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Form X ι} {Λ : Set X} {P χ : Coef X} {j n : ℕ}
    (hp : FullProfile s Λ P χ n K) (hj : j ≤ n) : FullProfile s Λ P χ j K :=
  ⟨hp.pos,fun i hi => hp.base i (hi.trans hj),fun i hi => hp.Y i (hi.trans hj),
    fun l i hi => hp.Z l i (hi.trans hj),fun l i hi => hp.U l i (hi.trans hj)⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {q δ d B J : ℝ}
  (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]

set_option maxHeartbeats 2400000 in
theorem upper_estimate (p : Parameters c q A₀ δ d B J) (hδ : δ ≤ 1) (C₀ K C C₁ K₁ K₂ : ℝ) (hT : 0 ≤ T) :
    ∀ᶠ L : ℝ in atTop, ∀ {h A M : ℝ} (hh : 0 < h), h ≤ c/8 → A = h*L → A ≤ A₀ → 1 ≤ M →
    let ρ := BoxMass.scaled μ ν h
    letI := BoxMass.scaled_haar μ ν hh
    ∀ (Λ : Set (Phase V)) (s : Form (Phase V) ι) (k : Test ρ Λ) (φ χ P P₁ : Coef (Phase V)) (W₀ : Phase V → ℂ),
      let Ω := omega V c (δ*A) 2
      let v := mult ρ Λ (weight L φ) k
      Ω ⊆ Λ → ∀ (hχ : tsupport χ.val ⊆ Ω),
      (∀ x ∈ omega V c (δ*A) 1, χ.val x = 1) →
      Function.support P.val ⊆ collar V c (δ*A) →
      (∀ x ∈ collar V c (δ*A), ‖P.val x‖ ≤ 1) →
      Selection μ c δ d B A h M (initial δ h L s.Y s.Z (raw k) W₀) →
      PhaseBounds c q δ A J s φ W₀ →
      family s (LineInput ι c (δ*A) q L h C₁ T v.val) →
      LineInput ι c (δ*A) q L h C₁ T (CoreNorm.momentum h s.Y v).val s.T →
      Profile s Λ P χ K → WeightBounds s Λ φ A C → Bounded s Λ C₀ →
      (∀ x ∈ Function.support χ.val, ((spray s ρ Λ).operator h k).val x = 0) →
      Function.support P₁.val ⊆ closedOmega V c (δ*A) (33/16) →
      (∀ x ∈ closedOmega V c (δ*A) (33/16), ‖P₁.val x‖ ≤ 1) →
      FullInput ι c (δ*A) q L h C₁ T v.val s.T →
      FullInput ι c (δ*A) q L h C₁ T (CoreNorm.momentum h s.Y v).val s.T →
      (∀ i, FullInput ι c (δ*A) q L h C₁ T
        ((δ:ℂ) • CoreNorm.momentum h (s.Z i) v).val s.T) →
      (∀ i, ∀ t : ℝ, |t| ≤ 1 → FullInput ι c (δ*A) q L h C₁ T v.val (s.T + t • s.U i)) →
      ∀ (β : ι → Phase V), holOn s β χ k →
      FullProfile s Λ P₁ χ 6 K₁ → 0 ≤ K₂ → CRProfile s β Λ P χ 0 (K₂/(δ*A)) →
      let w := localized φ χ hχ L k
      Upper s β (normalize s δ h w) φ h A δ (jetSum ι K₁ c A₀ T) 1 1 := by
  have hl : -4*Collars.rate q c < 0 := by
    linarith only [Collars.rate_pos p.qpos p.cpos]
  filter_upwards [cutoff_estimate (ι := ι) μ ν p hδ C₀ K C C₁ hT,
    Collars.margin hl (Residual.factor ι C₀ K C (c/8) (loss ι A₀ T)),
    Collars.margin hl (crLoss ι 0 K₂ δ (c/8) (loss ι A₀ T)), eventually_gt_atTop 0]
    with L hu hs₀ hc₀ hL
  rw [zero_mul, Real.exp_zero] at hs₀ hc₀
  intro h A M hh hs ha hA hm ρ
  letI := BoxMass.scaled_haar μ ν hh
  intro Λ s k φ χ P P₁ W₀ Ω v e hχ hi hP hP' a g f y hp hwb hco he hQ hQ' fv fy fz fu β hol
    hf hk hcr w
  obtain ⟨hn,_,spr,jets,cr⟩ := hu hh hs ha hA hm Λ s k φ χ P P₁ W₀ e hχ hi hP hP' a g f y
    hp hwb hco he hQ hQ' fv fy fz fu β hol
  refine ⟨normalize_norm hn, normalize_samples p.delta hn ?_, ?_, ?_⟩
  · intro j hj
    exact (jets j K₁ (profile_le hf hj)).trans (mul_le_mul_of_nonneg_right (jetCost_le ι hj) hn.le)
  · rw [normalize_physical A φ hn,one_mul]
    exact spr.trans (by rw [mul_assoc]; exact mul_le_of_le_one_right hh.le hs₀)
  · have hpos : 0 < A := ha.symm ▸ mul_pos hh hL
    rw [normalize_cr β A φ 0 hn]
    exact (cr 0 K₂ hk hcr).trans (by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hc₀ (div_nonneg hh.le hpos.le))

end
end OnePatch.Physical
