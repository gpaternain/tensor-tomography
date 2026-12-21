import PMJet
import PMPoly
import PMCoordinate
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Real
open scoped RealInnerProductSpace ContDiff ENat
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6400

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace JetFamily

variable {χ : ℝ × E → ℝ} {a : ℝ → ℝ × E → ℝ}

/-- The base coefficient controls scale, time and base position.
The cutoff controls the extra slope variable. -/
theorem of_cutoff (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (has : ContDiff ℝ ∞ (uncurry a)) (hac : HasCompactSupport (uncurry a)) :
    JetFamily (fun ε z => χ (z.1.1,z.2) * a ε z.1) := by
  refine ⟨(hs.comp (contDiff_snd.fst.fst.prodMk contDiff_snd.snd)).mul
    (has.comp (contDiff_fst.prodMk contDiff_snd.fst)),?_⟩
  let L := Homeomorph.prodAssoc ℝ (ℝ × E) E
  have he := (hac.prod (hc.image continuous_snd)).image L.continuous
  apply HasCompactSupport.of_support_subset_isCompact he
  rintro ⟨ε,⟨t,x⟩,q⟩ hq
  change χ (t,q) * a ε (t,x) ≠ 0 at hq
  have ha : (ε,t,x) ∈ support (uncurry a) := right_ne_zero_of_mul hq
  have ht : (t,q) ∈ support χ := left_ne_zero_of_mul hq
  exact ⟨((ε,t,x),q),⟨subset_closure ha,⟨(t,q),subset_closure ht,rfl⟩⟩,rfl⟩

theorem of_cutoff_mul (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (has : ContDiff ℝ ∞ (uncurry a)) (hac : HasCompactSupport (uncurry a))
    {p : E → ℝ} (hp : ContDiff ℝ ∞ p) :
    JetFamily (fun ε z => χ (z.1.1,z.2) * (a ε z.1 * p z.2)) := by
  simp only [← mul_assoc]
  exact (of_cutoff hs hc has hac).mul (b := fun _ z => p z.2) (hp.comp contDiff_snd.snd)

end JetFamily

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] {Ψ : ℝ → Type*}

private theorem smooth_symbol_mul {a b : Family E Ψ}
    (ha : ∃ p : E → ℝ, ContDiff ℝ ∞ p ∧ ∀ w, ScalarAction w a (fun _ q => p q))
    (hb : ∃ p : E → ℝ, ContDiff ℝ ∞ p ∧ ∀ w, ScalarAction w b (fun _ q => p q)) :
    ∃ p : E → ℝ, ContDiff ℝ ∞ p ∧ ∀ w, ScalarAction w (a*b) (fun _ q => p q) := by
  obtain ⟨p,hp,h⟩ := ha
  obtain ⟨r,hr,g⟩ := hb
  refine ⟨fun q => p q * r q,hp.mul hr,fun w v y q => ?_⟩
  change physical (action w a (action w b v)) y q = _
  rw [h w _ y q,g w v y q,Complex.ofReal_mul,mul_assoc]

private theorem smooth_symbol_coordinate (i : Index E) :
    ∃ p : E → ℝ, ContDiff ℝ ∞ p ∧
      ∀ w : Setting Ψ, ScalarAction w (sprayX i) (fun _ q => p q) :=
  ⟨fun q => ⟪sprayAxis i,q⟫,(innerSL ℝ (sprayAxis i)).contDiff,fun w => physical_coordinate w _⟩

theorem SprayMonomial.smooth_symbol {m f : Family E Ψ} (hm : SprayMonomial m f) :
    ∃ p : E → ℝ, ContDiff ℝ ∞ p ∧ ∀ w, ScalarAction w m (fun _ q => p q) := by
  cases hm with
  | constant =>
    refine ⟨fun _ => 1,contDiff_const,fun w v y q => ?_⟩
    rw [map_one,Complex.ofReal_one,one_mul]
    rfl
  | linear i => exact smooth_symbol_coordinate i
  | quadratic i j => exact smooth_symbol_mul (smooth_symbol_coordinate i) (smooth_symbol_coordinate j)
  | cubic i j k =>
    exact smooth_symbol_mul (smooth_symbol_mul (smooth_symbol_coordinate i)
      (smooth_symbol_coordinate j)) (smooth_symbol_coordinate k)

end
end OnePatch.Angular.Calculus.Realization
