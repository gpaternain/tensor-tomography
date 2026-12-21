import Laurent
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Continuation from the real ray to complex exterior slopes.
Only the radial half-line and the target circle are used. -/
namespace OnePatch.Physical.Geometry.Contour
open Laurent.Circle Set Filter Topology
noncomputable section
set_option maxHeartbeats 1200000

theorem exterior_unique {f g : ℂ → ℂ} {T : ℝ}
    (hf : ∀ z, T ≤ ‖z‖ → AnalyticAt ℂ f z) (hg : ∀ z, T ≤ ‖z‖ → AnalyticAt ℂ g z)
    (he : ∀ᶠ t : ℝ in atTop, f t = g t) : ∀ z, T ≤ ‖z‖ → f z = g z := by
  intro z hz
  let R := Complex.ofReal '' Ici ‖z‖
  let C := range (point ‖z‖)
  have hR : IsPreconnected R :=
    isPreconnected_Ici.image _ Complex.continuous_ofReal.continuousOn
  have hC : IsPreconnected C := isPreconnected_range (by unfold point; fun_prop)
  have hc : IsPreconnected (R ∪ C) :=
    hR.union (‖z‖ : ℂ) ⟨‖z‖,mem_Ici.mpr le_rfl,rfl⟩ ⟨0,by simp [point]⟩ hC
  have hs : ∀ w ∈ R ∪ C, T ≤ ‖w‖ := by
    rintro _ (⟨r,hr,rfl⟩ | ⟨θ,rfl⟩)
    · rw [Complex.norm_real,Real.norm_eq_abs]
      exact hz.trans ((show ‖z‖ ≤ r from hr).trans (le_abs_self _))
    · rw [point,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_of_nonneg (norm_nonneg _)]
      exact hz
  have ha : AnalyticOnNhd ℂ f (R ∪ C) := fun w hw => hf _ (hs w hw)
  have hb : AnalyticOnNhd ℂ g (R ∪ C) := fun w hw => hg _ (hs w hw)
  obtain ⟨r,hr⟩ := eventually_atTop.1 he
  let b := max r ‖z‖
  have hd : Tendsto Complex.ofReal (𝓝[>] b) (𝓝[≠] (b:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(Complex.continuous_ofReal.tendsto b).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact fun heq => (ne_of_gt (show b < y from hy)) (Complex.ofReal_injective heq)
  have heq : ∃ᶠ w in 𝓝[≠] (b:ℂ), f w = g w := by
    apply hd.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hr y ((le_max_left _ _).trans (show b < y from hy).le)
  have hx : (b:ℂ) ∈ R ∪ C := Or.inl ⟨b,mem_Ici.mpr (le_max_right _ _),rfl⟩
  exact ha.eqOn_of_preconnected_of_frequently_eq hb hc hx heq
    (show z ∈ R ∪ C from Or.inr ⟨z.arg,Complex.norm_mul_exp_arg_mul_I z⟩)

end
end OnePatch.Physical.Geometry.Contour
