import PMVerticalCompact
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Real
open scoped RealInnerProductSpace ContDiff ENat
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6400


/-- A partial derivative in a smooth family of slices passing through each point.
Its support remains inside the support of the original function. -/
theorem jet_slice {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → ℝ}
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (g : X → Y → X) (p v : X → Y) (hg : ContDiff ℝ ∞ (uncurry g))
    (hp : ContDiff ℝ ∞ p) (hv : ContDiff ℝ ∞ v)
    (he : ∀ z, g z (p z) = z) :
    ContDiff ℝ ∞ (fun z => -fderiv ℝ (fun t => f (g z t)) (p z) (v z)) ∧
    HasCompactSupport (fun z => -fderiv ℝ (fun t => f (g z t)) (p z) (v z)) := by
  have h : ContDiff ℝ ∞ (uncurry (fun z t => f (g z t))) := hs.comp hg
  refine ⟨(h.fderiv_apply hp hv (by simp)).neg,hc.mono' ?_⟩
  intro z hz
  by_contra hzero
  have hd : ContDiff ℝ ∞ (g z) := hg.comp (contDiff_const.prodMk contDiff_id)
  have eq : fderiv ℝ (f ∘ g z) (p z) = 0 := by
    rw [fderiv_comp _ (hs.differentiable (by simp) _) (hd.differentiable (by simp) _),
      he z,fderiv_of_not_mem_tsupport ℝ hzero]
    rfl
  change -(fderiv ℝ (f ∘ g z) (p z) (v z)) ≠ 0 at hz
  exact hz (by rw [eq]; simp)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Joint regularity and support with the scale as one of the variables. -/
structure JetFamily (a : ℝ → (ℝ × E) × E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (uncurry a)
  compact : HasCompactSupport (uncurry a)

structure JetCompact (a : (ℝ × E) × E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ a
  compact : HasCompactSupport a

namespace JetFamily

variable {a b : ℝ → (ℝ × E) × E → ℝ}

theorem at_scale (h : JetFamily a) (ε : ℝ) : JetCompact (a ε) := by
  refine ⟨h.smooth.comp (contDiff_const.prodMk contDiff_id),?_⟩
  apply HasCompactSupport.of_support_subset_isCompact (h.compact.image continuous_snd)
  intro z hz
  exact ⟨(ε,z),subset_closure (show (ε,z) ∈ support (uncurry a) from hz),rfl⟩

theorem mul (h : JetFamily a) (hb : ContDiff ℝ ∞ (uncurry b)) :
    JetFamily (fun ε z => a ε z * b ε z) :=
  ⟨h.smooth.mul hb,h.compact.mul_right (f' := uncurry b)⟩

theorem coord (h : JetFamily a) (i : E) :
    JetFamily (fun ε z => a ε z * ⟪i,z.2⟫) :=
  h.mul (b := fun _ z => ⟪i,z.2⟫) ((innerSL ℝ i).contDiff.comp contDiff_snd.snd)

end JetFamily

namespace JetCompact

variable {a b : (ℝ × E) × E → ℝ}

theorem mul (h : JetCompact a) (hb : ContDiff ℝ ∞ b) :
    JetCompact (fun z => a z * b z) :=
  ⟨h.smooth.mul hb,h.compact.mul_right (f' := b)⟩

theorem coord (h : JetCompact a) (i : E) :
    JetCompact (fun z => a z * ⟪i,z.2⟫) :=
  h.mul (b := fun z => ⟪i,z.2⟫) ((innerSL ℝ i).contDiff.comp contDiff_snd)

end JetCompact

end
end OnePatch.Angular.Calculus.Realization
