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

theorem dx (h : JetFamily a) (i : E) :
    JetFamily (fun ε z => -fderiv ℝ (fun x => a ε ((z.1.1,x),z.2)) z.1.2 i) := by
  have d := jet_slice h.smooth h.compact
    (fun z (x : E) => (z.1, (z.2.1.1,x),z.2.2)) (fun z => z.2.1.2) (fun _ => i)
    (contDiff_fst.fst.prodMk ((contDiff_fst.snd.fst.fst.prodMk contDiff_snd).prodMk
      contDiff_fst.snd.snd)) contDiff_snd.fst.snd contDiff_const (fun _ => rfl)
  exact ⟨d.1,d.2⟩

theorem dq (h : JetFamily a) (i : E) :
    JetFamily (fun ε z => -fderiv ℝ (fun q => a ε (z.1,q)) z.2 i) := by
  have d := jet_slice h.smooth h.compact
    (fun z (q : E) => (z.1,z.2.1,q)) (fun z => z.2.2) (fun _ => i)
    (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk contDiff_snd))
    contDiff_snd.snd contDiff_const (fun _ => rfl)
  exact ⟨d.1,d.2⟩

theorem flow (h : JetFamily a) :
    JetFamily (fun ε z => -fderiv ℝ (fun y => a ε (y,z.2)) z.1 (1,z.2)) := by
  have d := jet_slice h.smooth h.compact
    (fun z (y : ℝ × E) => (z.1,y,z.2.2)) (fun z => z.2.1) (fun z => (1,z.2.2))
    (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd.snd))
    contDiff_snd.fst (contDiff_const.prodMk contDiff_snd.snd) (fun _ => rfl)
  exact ⟨d.1,d.2⟩

end JetFamily

namespace JetCompact

variable {a : (ℝ × E) × E → ℝ} {c : ℝ}

theorem dx (h : JetCompact a) (i : E) :
    JetCompact (fun z => -fderiv ℝ (fun x => a ((z.1.1,x),z.2)) z.1.2 i) := by
  have d := jet_slice h.smooth h.compact
    (fun z (x : E) => ((z.1.1,x),z.2)) (fun z => z.1.2) (fun _ => i)
    ((contDiff_fst.fst.fst.prodMk contDiff_snd).prodMk contDiff_fst.snd)
    contDiff_fst.snd contDiff_const (fun _ => rfl)
  exact ⟨d.1,d.2⟩

theorem dq (h : JetCompact a) (i : E) :
    JetCompact (fun z => -fderiv ℝ (fun q => a (z.1,q)) z.2 i) := by
  have d := jet_slice h.smooth h.compact
    (fun z (q : E) => (z.1,q)) (fun z => z.2) (fun _ => i)
    (contDiff_fst.fst.prodMk contDiff_snd) contDiff_snd contDiff_const (fun _ => rfl)
  exact ⟨d.1,d.2⟩

theorem flow (h : JetCompact a) :
    JetCompact (fun z => -fderiv ℝ (fun y => a (y,z.2)) z.1 (1,z.2)) := by
  have d := jet_slice h.smooth h.compact
    (fun z (y : ℝ × E) => (y,z.2)) (fun z => z.1) (fun z => (1,z.2))
    (contDiff_snd.prodMk contDiff_fst.snd) contDiff_fst (contDiff_const.prodMk contDiff_snd) (fun _ => rfl)
  exact ⟨d.1,d.2⟩

theorem dx_of_constant (hs : ContDiff ℝ ∞ a) (hc : HasCompactSupport (fun z => a z - c)) (i : E) :
    JetCompact (fun z => -fderiv ℝ (fun x => a ((z.1.1,x),z.2)) z.1.2 i) := by
  have h : JetCompact (fun z => a z - c) := ⟨hs.sub contDiff_const,hc⟩
  simpa only [fderiv_sub_const] using h.dx i

theorem dq_of_constant (hs : ContDiff ℝ ∞ a) (hc : HasCompactSupport (fun z => a z - c)) (i : E) :
    JetCompact (fun z => -fderiv ℝ (fun q => a (z.1,q)) z.2 i) := by
  have h : JetCompact (fun z => a z - c) := ⟨hs.sub contDiff_const,hc⟩
  simpa only [fderiv_sub_const] using h.dq i

theorem flow_of_constant (hs : ContDiff ℝ ∞ a) (hc : HasCompactSupport (fun z => a z - c)) :
    JetCompact (fun z => -fderiv ℝ (fun y => a (y,z.2)) z.1 (1,z.2)) := by
  have h : JetCompact (fun z => a z - c) := ⟨hs.sub contDiff_const,hc⟩
  simpa only [fderiv_sub_const] using h.flow

end JetCompact

end
end OnePatch.Angular.Calculus.Realization
