import RCellIncoming
import Mathlib.Analysis.NormedSpace.Extend

/-! Removing a smooth one-form germ amounts to subtracting an affine
polynomial in the slope. The slope embedding needs only a real
retraction which kills the purely imaginary directions. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 210000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {k : ℕ} {T ρ r : ℝ} {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {F G : Space V → ℝ × V → ℂ} {J : (ℝ × V) →L[ℝ] (Fin k → ℂ)}
    {W : Space V × (Fin k → ℂ) → ℂ}

theorem Extension.subtract_germ (g : Extension T ρ r F P J W)
    (R : (Fin k → ℂ) →L[ℝ] (ℝ × V)) (hr : ∀ u, R (J u) = u)
    (hi : ∀ u, R (Complex.I • J u) = 0)
    (L : Space V → Velocity V →L[ℝ] ℝ)
    (hs : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ L x)
    (he : ∀ᶠ y in 𝓝 ((0 : Space V),(0 : ℝ × V)),
      G y.1 y.2 = F y.1 y.2 - (L y.1 (1,y.2) : ℂ)) :
    SingleExtension G := by
  obtain ⟨ε,hε,hsub⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hs
  let b := min r (min δ ε)
  let t := min ρ ε
  have hb : 0 < b := lt_min g.patch (lt_min hδ hε)
  have ht : 0 < t := lt_min (lt_trans (by have := g.positive; positivity) g.margin) hε
  have hp : 0 < 8 / t := by positivity
  let B (x : Space V) := (L x).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × V))
  let C (x : Space V) := Complex.ofRealCLM.comp (B x)
  let a (x : Space V) : ℂ := L x (1,0)
  let Q := fun x => constFormalMultilinearSeries ℝ (ℝ × V) (a x) + (C x).fpowerSeries 0
  let U := fun y : Space V × (Fin k → ℂ) =>
    W y - (a y.1 + (((B y.1).comp R).extendTo𝕜' y.2 : ℂ))
  have hb' : ball (0 : Space V) b ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have ht' : ∀ {X : Type} [NormedAddCommGroup X], ball (0:X) t ⊆ ball 0 ρ :=
    fun {_} [_] => ball_subset_ball (min_le_left _ _)
  have hl (x : Space V) (hx : x ∈ ball 0 b) : ContDiffAt ℝ ∞ L x :=
    hd ((mem_ball.mp hx).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have eq (x : Space V) (hx : x ∈ ball 0 b) (u : ℝ × V) (hu : u ∈ ball 0 t) :
      G x u = F x u - (a x + C x u) := by
    have hm : dist (x,u) ((0 : Space V),(0 : ℝ × V)) < ε := by
      rw [Prod.dist_eq,max_lt_iff]
      exact ⟨(mem_ball.mp hx).trans_le ((min_le_right _ _).trans (min_le_right _ _)),
        (mem_ball.mp hu).trans_le (min_le_right _ _)⟩
    rw [hsub hm]
    have hv : ((1,u) : Velocity V) = (1,0) + (0,u) := by simp
    simp only [hv,map_add,Complex.ofReal_add]
    rfl
  refine ⟨8/t,t,b,fun x => P x - Q x,k,J,U,hp,?_,hb,
    (min_le_left _ _).trans g.small,g.norm,?_,?_,?_,?_⟩
  · rw [inv_eq_one_div,div_lt_iff₀ (by positivity)]
    have e : t * (8/t) = 8 := by field_simp
    linarith
  · intro x hx
    have h₀ : HasFPowerSeriesOnBall (fun u => a x + C x u) (Q x) 0 ⊤ :=
      hasFPowerSeriesOnBall_const.add ((C x).hasFPowerSeriesOnBall 0)
    have h₁ := ENNReal.ofReal_pos.mpr ht
    apply (((g.series x (hb' hx)).mono h₁ (ENNReal.ofReal_le_ofReal (min_le_left _ _))).sub
      (h₀.mono h₁ le_top)).congr
    rw [Metric.emetric_ball]
    exact fun u hu => (eq x hx u hu).symm
  · intro x hx z hz
    have hL : ContDiffAt ℝ ∞ (fun y : Space V × (Fin k → ℂ) => L y.1) (x,z) :=
      (hl x hx).comp (x,z) (f := Prod.fst) contDiffAt_fst
    have hB : ContDiffAt ℝ ∞ (fun y : Space V × (Fin k → ℂ) => B y.1) (x,z) :=
      hL.clm_comp contDiffAt_const
    have h₀ : ContDiffAt ℝ ∞ (fun y : Space V × (Fin k → ℂ) => a y.1) (x,z) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hL.clm_apply contDiffAt_const)
    have hR : ContDiffAt ℝ ∞ (fun y : Space V × (Fin k → ℂ) => R y.2) (x,z) :=
      R.contDiff.contDiffAt.comp (x,z) contDiffAt_snd
    have hI : ContDiffAt ℝ ∞ (fun y : Space V × (Fin k → ℂ) => R (Complex.I • y.2)) (x,z) :=
      R.contDiff.contDiffAt.comp (x,z) (contDiffAt_snd.const_smul Complex.I)
    have h₁ := Complex.ofRealCLM.contDiff.contDiffAt.comp (x,z) (hB.clm_apply hR)
    have h₂ := Complex.ofRealCLM.contDiff.contDiffAt.comp (x,z) (hB.clm_apply hI)
    exact (g.smooth x (hb' hx) z (ht' hz)).sub (h₀.add (h₁.sub
      ((contDiffAt_const (c := Complex.I)).mul h₂)))
  · intro x hx z hz
    exact (g.holo x (hb' hx) z (ht' hz)).sub
      ((differentiableAt_const (a x)).add (((B x).comp R).extendTo𝕜' :
        (Fin k → ℂ) →L[ℂ] ℂ).differentiableAt)
  · intro x hx u hu
    rw [eq x hx u hu]
    simp only [U,g.agree x (hb' hx) u (ht' hu),ContinuousLinearMap.extendTo𝕜'_apply,
      ContinuousLinearMap.comp_apply,hr]
    change F x u - (a x + ((B x u : ℂ) - Complex.I * (B x (R (Complex.I • J u)) : ℂ))) = _
    rw [hi,map_zero,Complex.ofReal_zero,mul_zero,sub_zero]
    rfl

end
end OnePatch.Physical.Geometry.Contour
