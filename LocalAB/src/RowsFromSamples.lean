import PhysicalRows
import TermBounds

/-! Realize the CR rows using the unscaled samples for the adjoint
remainder. The spray itself may contain transverse momenta. Their
separate jet bound B/δ affects only the Z commutator price. -/
namespace OnePatch.Physical
open MeasureTheory Curvature Model Perturbation Concrete
noncomputable section

variable {X ι κ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure] {Ω : Set X}
    {h B ρ δ : ℝ} {w : Test μ Ω} {s : Form X ι} {z : κ → Mon μ Ω s h}

def rowDir (μ : Measure X) [μ.IsAddHaarMeasure] (Ω : Set X) (h : ℝ) (x : X) :
    Direction (mult μ Ω) h :=
  Perturbation.momentum (coord μ Ω x) (symmetric x h)

omit [FiniteDimensional ℝ X] in
theorem inputs_Z (hp : ∀ i, SmoothMon s (z i)) (hw : SampleSet s w h δ B)
    (hd : 0 < δ) (hd' : δ ≤ 1) :
    Input z w (B/δ) := by
  refine ⟨fun i => (hp i).bound, fun i => ?_⟩
  exact samples_le (sample_any hw hd hd' (hp i).dir)
    ((hp i).order.trans (by decide : 3 ≤ 6)) le_rfl

theorem regular_Z (hp : ∀ i, SmoothMon s (z i)) (j : ι) :
    Perturbation.Regular (rowDir μ Ω h (s.Z j)) z := by
  exact ⟨Concrete.commute_D μ Ω _ _ h,fun i => (hp i).mom (s.Z j),
    fun i => bound_mult ((hp i).Z j)⟩

variable [Fintype ι] [DecidableEq ι] [Fintype κ] {a : Coordinates ι (mult μ Ω)}
    {b g : ι → Coef X} {d : ι → κ → ℝ}

theorem rows_from_samples (β : ι → X)
    (hu : ∀ i, a.U i = coord μ Ω (s.U i)) (hv : ∀ i, a.V i = coord μ Ω (β i))
    (hp : ∀ i, SmoothMon s (z i)) (hl : ∀ i, light s h (z i).X.op)
    (q : RowBounds a (rowDir μ Ω h s.S) (fun j => rowDir μ Ω h (s.Z j)) z b g ρ d)
    (hw : SampleSet s w h δ B) :
    CRRows a (rowDir μ Ω h s.S) (fun j => rowDir μ Ω h (s.Z j)) z b g w ρ B d := by
  refine row_data ?_ q hw.base.base ?_ ?_
  · exact ⟨fun i => ⟨_,hu i⟩,fun i => ⟨_,hv i⟩,⟨s.T,rfl⟩,Or.inr ⟨s.S,rfl⟩,
      fun i => Or.inr ⟨s.Z i,rfl⟩,fun i => is_momentum (hp i).dir⟩
  · exact fun i => samples_le hw.base ((hp i).order.trans (by decide : 3 ≤ 6)) le_rfl
  · exact fun i => samples_le (sample_ord hw (hl i)) ((hp i).order.trans (by decide : 3 ≤ 6)) le_rfl

end
end OnePatch.Physical
