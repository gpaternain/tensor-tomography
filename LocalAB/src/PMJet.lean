import PMJetDerivative
import PMJetReflected
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Real
open scoped RealInnerProductSpace ContDiff ENat
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6400

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace JetFamily
variable {a b : ℝ → (ℝ × E) × E → ℝ}

theorem neg (h : JetFamily a) : JetFamily (fun ε z => -a ε z) :=
  ⟨h.smooth.neg,h.compact.comp_left (g := Neg.neg) neg_zero⟩

theorem add (h : JetFamily a) (k : JetFamily b) :
    JetFamily (fun ε z => a ε z + b ε z) :=
  ⟨h.smooth.add k.smooth,h.compact.add k.compact⟩

theorem mul_left (h : JetFamily a) (hb : ContDiff ℝ ∞ (uncurry b)) :
    JetFamily (fun ε z => b ε z * a ε z) :=
  ⟨hb.mul h.smooth,h.compact.mul_left (f := uncurry b)⟩

variable {c : ℝ → ℝ}

theorem dx_of_constant (hs : ContDiff ℝ ∞ (uncurry a)) (hd : ContDiff ℝ ∞ c)
    (hc : HasCompactSupport (fun z : ℝ × (ℝ × E) × E => a z.1 z.2 - c z.1)) (i : E) :
    JetFamily (fun ε z => -fderiv ℝ (fun x => a ε ((z.1.1,x),z.2)) z.1.2 i) := by
  have h : JetFamily (fun ε z => a ε z - c ε) := ⟨hs.sub (hd.comp contDiff_fst),hc⟩
  simpa only [fderiv_sub_const] using h.dx i

theorem dq_of_constant (hs : ContDiff ℝ ∞ (uncurry a)) (hd : ContDiff ℝ ∞ c)
    (hc : HasCompactSupport (fun z : ℝ × (ℝ × E) × E => a z.1 z.2 - c z.1)) (i : E) :
    JetFamily (fun ε z => -fderiv ℝ (fun q => a ε (z.1,q)) z.2 i) := by
  have h : JetFamily (fun ε z => a ε z - c ε) := ⟨hs.sub (hd.comp contDiff_fst),hc⟩
  simpa only [fderiv_sub_const] using h.dq i

theorem flow_of_constant (hs : ContDiff ℝ ∞ (uncurry a)) (hd : ContDiff ℝ ∞ c)
    (hc : HasCompactSupport (fun z : ℝ × (ℝ × E) × E => a z.1 z.2 - c z.1)) :
    JetFamily (fun ε z => -fderiv ℝ (fun y => a ε (y,z.2)) z.1 (1,z.2)) := by
  have h : JetFamily (fun ε z => a ε z - c ε) := ⟨hs.sub (hd.comp contDiff_fst),hc⟩
  simpa only [fderiv_sub_const] using h.flow

end JetFamily

namespace JetCompact
variable {a b : (ℝ × E) × E → ℝ}

theorem neg (h : JetCompact a) : JetCompact (fun z => -a z) :=
  ⟨h.smooth.neg,h.compact.comp_left (g := Neg.neg) neg_zero⟩

theorem add (h : JetCompact a) (k : JetCompact b) :
    JetCompact (fun z => a z + b z) :=
  ⟨h.smooth.add k.smooth,h.compact.add k.compact⟩

theorem mul_left (h : JetCompact a) (hb : ContDiff ℝ ∞ b) :
    JetCompact (fun z => b z * a z) :=
  ⟨hb.mul h.smooth,h.compact.mul_left (f := b)⟩

end JetCompact

end
end OnePatch.Angular.Calculus.Realization
