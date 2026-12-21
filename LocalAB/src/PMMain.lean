import PMGerm
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Real
open scoped RealInnerProductSpace ContDiff ENat
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6400

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : (ℝ × E) × E → ℝ}

/-- A compact plateau gives the principal phase, with the fixed exterior value. -/
theorem main_phase (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (ht : ∃ s : ℝ, s < 1/4 ∧ ∀ z : (ℝ × E) × E, s < |z.1.1| → a z = 0)
    (hr : ∀ z, a z ∈ Set.Icc (0:ℝ) 1) :
    CompactPhase (fun y q => 10 * a (y,q) - 10) ∧
    HasCompactSupport (fun z : (ℝ × E) × E => 10 * a z - 10 + 10) ∧
    (∀ z, 10 * a z - 10 ≤ 0) := by
  have hk : HasCompactSupport (fun z => 10 * a z - 10 + 10) := by
    simp only [sub_add_cancel]
    exact hc.mul_left (f := fun _ => 10)
  refine ⟨⟨?_,?_,?_⟩,hk,fun z => ?_⟩
  · exact (contDiff_const.mul (ha.comp
      ((contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd))).sub contDiff_const
  · refine ⟨-10,?_⟩
    simp only [sub_neg_eq_add]
    exact hk.comp_homeomorph (Homeomorph.prodAssoc ℝ E E).symm
  · obtain ⟨s,hs,h⟩ := ht
    refine ⟨s,hs,fun t hst => ⟨-10,fun x q => ?_⟩⟩
    rw [h ((t,x),q) hst,mul_zero,zero_sub]
  · linarith [(hr z).2]

/-- The active set of the principal phase can be tested by a single
directional derivative of the plateau along the full drift field. -/
theorem drift_main (ha : ContDiff ℝ ∞ a) (χ : ℝ × E → E → ℝ)
    (g : ℝ × E → E → E) (y : ℝ × E) (q : E) :
    driftPhase χ g (fun y q => 10 * a (y,q) - 10) y q =
      10 * fderiv ℝ a (y,q) ((1,q),χ y q • g y q) := by
  have hd := (ha.differentiable (by simp) (y,q)).hasFDerivAt
  have hy := hd.comp (f := fun z : ℝ × E => (z,q)) y
    ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const q y))
  have hq := hd.comp (f := fun z : E => (y,z)) q
    ((hasFDerivAt_const (𝕜 := ℝ) y q).prodMk (hasFDerivAt_id q))
  have by' : fderiv ℝ (fun z => 10 * a (z,q) - 10) y (1,q) =
      10 * fderiv ℝ a (y,q) ((1,q),0) := by
    have h₁ : HasFDerivAt (𝕜 := ℝ) (fun z => 10 * a (z,q) - 10) _ y :=
      (hy.const_mul 10).sub_const 10
    rw [h₁.fderiv]
    rfl
  have bq : fderiv ℝ (fun z => 10 * a (y,z) - 10) q (g y q) =
      10 * fderiv ℝ a (y,q) (0,g y q) := by
    have h₂ : HasFDerivAt (𝕜 := ℝ) (fun z => 10 * a (y,z) - 10) _ q :=
      (hq.const_mul 10).sub_const 10
    rw [h₂.fderiv]
    rfl
  have eq : (((1,q),χ y q • g y q) : (ℝ × E) × E) =
      ((1,q),0) + χ y q • ((0 : ℝ × E),g y q) := by
    ext <;> simp
  rw [driftPhase,by',bq,eq,map_add,map_smul,smul_eq_mul]
  ring

end
end OnePatch.Angular.Calculus.Realization
