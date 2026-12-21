import Selection

/-! Control of the transverse derivatives by the real mass on the outer
collar. The derivative with the factor δ has the same exponential
bound as the field itself. We remove this factor only after integration. -/
namespace OnePatch.Concrete
open Set MeasureTheory Metric Boxes Filter CoreNorm
noncomputable section

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {c q A₀ δ d B J A L M : ℝ} {Λ : Set (Phase V)}
  (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]

theorem slope_masses (p : Parameters c q A₀ δ d B J) :
    ∀ᶠ L : ℝ in atTop, ∀ {h A M : ℝ} (hh : 0 < h), h ≤ c → A = h*L → A ≤ A₀ → 0 < M →
    letI := BoxMass.scaled_haar μ ν hh
    ∀ (Λ : Set (Phase V)) (s : Form (Phase V) ι) (k : Test (BoxMass.scaled μ ν h) Λ) (φ : Coef (Phase V)) (W₀ : Phase V → ℂ),
      Selection μ c δ d B A h M (initial δ h L s.Y s.Z (raw k) W₀) →
      PhaseBounds c q δ A J s φ W₀ →
      let v := mult (BoxMass.scaled μ ν h) Λ (weight L φ) k
      ∀ i, smallOn (BoxMass.scaled μ ν h) c (δ*A) q L M
        ((δ:ℂ) • CoreNorm.momentum h (s.Z i) v).val := by
  filter_upwards [BoxMass.collar_input (H := Data ι) μ ν p.qpos p.cpos p.delta p.growth p.wide.le
      p.width (1+J) (add_nonneg zero_le_one p.shift) p.gap] with L hu
  intro h A M hh _ ha hA hm
  letI := BoxMass.scaled_haar μ ν hh
  intro Λ s k φ W₀ a g v i
  obtain ⟨R,hR,hcap⟩ := a.cap
  apply hu hh ha hA hm.le _ a.hol a.cont a.int a.large hR hcap
  intro x hx
  exact (compare_weighted (k := raw k) (v := v) ha (Filter.EventuallyEq.refl _ _)
    (g.formula x (Or.inr hx)) (g.shift x (Or.inr hx))).2.2 i

variable {ρ : Measure (Phase V)} [ρ.IsAddHaarMeasure] {P : Coef (Phase V)}

theorem small_mult {b : ℝ} (hc : 0 < c) (hb : 0 < b) (hm : 0 ≤ M) {w : Test ρ Λ}
    (hs : smallOn ρ c b q L M w.val) (hp : Function.support P.val ⊆ collar V c b)
    (hp' : ∀ x ∈ collar V c b, ‖P.val x‖ ≤ 1) :
    ‖mult ρ Λ P w‖ ≤ M*Real.exp (-5*Collars.rate q c*L) := by
  have hi : collar V c b ⊆ outer V c b := by
    intro x hx
    simpa using shift_collar hc hb (0 : Coord V) (by rw [norm_zero]; positivity) hx
  have hnorm (x : Phase V) : ‖(mult ρ Λ P w).val x‖ ≤ ‖w.val x‖ := by
    change ‖P.val x * w.val x‖ ≤ _
    by_cases he : P.val x = 0
    · simp [he]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hp' x (hp he))
  have he : (∫ x in outer V c b, ‖(mult ρ Λ P w).val x‖^2 ∂ρ) =
      ∫ x, ‖(mult ρ Λ P w).val x‖^2 ∂ρ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have h₀ : P.val x = 0 := by
      exact Classical.byContradiction fun hne => hx (hi (hp hne))
    change ‖P.val x * w.val x‖^2 = _
    simp [h₀]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_integral, ← he]
  exact (integral_mono (finite_sq _).integrableOn (finite_sq _).integrableOn
    (fun x => pow_le_pow_left₀ (norm_nonneg _) (hnorm x) 2)).trans hs

theorem slope_mult (hc : 0 < c) (hb : 0 < δ*A) (hδ : 0 < δ) (hm : 0 ≤ M)
    {w : Test ρ Λ} (hs : smallOn ρ c (δ*A) q L M ((δ:ℂ) • w).val)
    (hp : Function.support P.val ⊆ collar V c (δ*A))
    (hp' : ∀ x ∈ collar V c (δ*A), ‖P.val x‖ ≤ 1) :
    ‖mult ρ Λ P w‖ ≤ δ⁻¹ * (M*Real.exp (-5*Collars.rate q c*L)) := by
  have he := small_mult hc hb hm hs hp hp'
  rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hδ.le] at he
  exact (le_inv_mul_iff₀ hδ).mpr he

end
end OnePatch.Concrete
