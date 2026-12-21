import PMJetCore
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Real
open scoped RealInnerProductSpace ContDiff ENat
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6400

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace JetFamily

variable {a : ℝ → (ℝ × E) × E → ℝ}

def reflection (a : ℝ → (ℝ × E) × E → ℝ) (z : ℝ × ℝ × E) (q : E) : ℂ :=
  reflected (curry (a z.1)) z.2 q

theorem reflection_compact (h : JetFamily a) :
    ContDiff ℝ ∞ (uncurry (reflection a)) ∧ HasCompactSupport (uncurry (reflection a)) := by
  let e : E ≃ₜ E := (Homeomorph.neg E).trans (Homeomorph.smulOfNeZero (2*π) (by positivity))
  let L := ((Homeomorph.refl (ℝ × ℝ × E)).prodCongr e).trans
    (Homeomorph.prodAssoc ℝ (ℝ × E) E)
  have hL : ContDiff ℝ ∞ (⇑L) := contDiff_fst.fst.prodMk
    (contDiff_fst.snd.prodMk (contDiff_snd.neg.const_smul (2*π)))
  exact ⟨Complex.ofRealCLM.contDiff.comp (h.smooth.comp hL),
    (h.compact.comp_homeomorph L).comp_left (g := Complex.ofReal) Complex.ofReal_zero⟩

theorem reflected_bounds (h : JetFamily a) :
    ∃ S : Set E, IsCompact S ∧ ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ ε y, ContDiff ℝ ∞ (reflected (curry (a ε)) y) ∧
        tsupport (reflected (curry (a ε)) y) ⊆ S ∧
        ∀ n ≤ m, ∀ q, ‖iteratedFDeriv ℝ n (reflected (curry (a ε)) y) q‖ ≤ B := by
  obtain ⟨hs,hc⟩ := h.reflection_compact
  let S := Prod.snd '' tsupport (uncurry (reflection a))
  have hS : IsCompact S := hc.image continuous_snd
  refine ⟨S,hS,fun m => ?_⟩
  obtain ⟨B,hB,b⟩ := uniform_slope_jets hs hc m
  refine ⟨B,hB,fun ε y => ?_⟩
  change ContDiff ℝ ∞ (reflection a (ε,y)) ∧ tsupport (reflection a (ε,y)) ⊆ S ∧ _
  refine ⟨hs.comp (contDiff_const.prodMk contDiff_id),closure_minimal ?_ hS.isClosed,b (ε,y)⟩
  intro q hq
  exact ⟨((ε,y),q),subset_closure (show ((ε,y),q) ∈ support (uncurry (reflection a)) from hq),rfl⟩

end JetFamily

end
end OnePatch.Angular.Calculus.Realization
