import PMPoint
import PMFinite
import PMBound
import PMRate

/-! The local theorem. The smallness threshold is uniform over all
admissible phases and all smooth inputs. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6200
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] {Ψ : ℝ → Type*}
variable {P Q : Family E Ψ} {U : (Family E Ψ)ˣ} {w : Setting Ψ}
open OnePatch.Midpoint Metric
variable {n : ℕ} [Measure.IsAddHaarMeasure (volume : Measure (ℝ × E))]

variable {ι : Type*}

/-- A product germ of holomorphy from a pointwise tube for a finite
smooth spray. The phases and all their derivatives may depend on ε. -/
theorem LocalSpray.holomorphic (R : LocalSpray E ι) (b : OrthonormalBasis (Fin n) ℝ E) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε, 0 < ε → ε < ρ →
      ∀ (T : TubePhases E) (u : (ℝ × E) × E → ℂ) (r : ℝ),
        OnTube b R.χ (R.g ε) (R.lower ε) T u r → HolomorphicSlope b u r := by
  let Ω : ℝ → Type := fun _ => TubePhases E
  let p : ∀ ε, Ω ε → ℝ × E → E → ℝ := fun _ T => T.p
  have hp : ∀ ε ψ, CompactPhase (p ε ψ) := fun _ T => T.main
  obtain ⟨U,hU⟩ := exists_phase_weight (Ψ := Ω)
    (p := fun w => w.weight.p) (fun w => w.weight.main)
  obtain ⟨J,hJ⟩ := exists_phase_weight (Ψ := Ω)
    (p := fun w => w.weight.j) (fun w => w.weight.ends)
  let W : PatchWeights E U J := ⟨fun w => w.weight.p, fun w => w.weight.j,
    fun w => slopeGradient w.weight.p, fun w => slopeGradient w.weight.j,
    hU,hJ,fun w => w.weight.main.hasDeriv,fun w => w.weight.ends.hasDeriv⟩
  obtain ⟨X,P,F,hX,hP,hE⟩ := R.realization (Ψ := Ω) (U := U) (p := p) hp hU
  let D : Family E Ω := U.inv * bracket (transport E Ω + X * P) U.val
  have hd : bracket (transport E Ω + X * P) U.val = U.val * D := by
    exact (Units.mul_inv_cancel_left U _).symm
  have comm := ScalarAction.commute_weight (Ψ := Ω) (Q := X) (U := U) (a := fun _ => R.χ)
    (p := fun w => w.weight.p) hX hU
  obtain ⟨ρ,hρ,main⟩ := polynomial_tube_germ (Ψ := Ω) (P := P) (χ := X)
    (F := F) (D := D) (C := physicalCoefficients E Ω) (U := U) (J := J) b W
    (physical_shift (U := U) (p := p) hp hU)
    hE.cutoff hE.correction hE.identity comm hd
  refine ⟨ρ,hρ,?_⟩
  intro ε he hε T u r h
  obtain ⟨c,M,L,G,hc,hsl,hg⟩ := T.main.slope_bounds h.sign
  obtain ⟨_,_,_,H,_,_,hh⟩ := T.ends.slope_bounds h.endSign
  obtain ⟨B,hB⟩ := T.main.support_ball h.background
  obtain ⟨K,hK,hk⟩ := T.main.rate_bound R.cont_cut (R.cont_drift ε)
  obtain ⟨A,ha,t⟩ := main ε he hε T c M L (max G H) hc
  obtain ⟨v,hv,back⟩ := h.realize
  let w₀ : Setting Ω := ⟨ε,T,A,1,he,ha,le_rfl⟩
  let f := action w₀ (transport E Ω + P) v
  let g := action w₀ P v
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  haveI : IsFiniteMeasure (volume.restrict (ball (0 : E) B)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  apply back
  refine t A le_rfl v f g (ball (0 : E) B) K r hK h.pos ?_
  filter_upwards with N
  intro hn hA
  let w : Setting Ω := ⟨ε,T,A,N,he,hA,hn⟩
  have fixP := DriftAction.fixed (g := R.g ε) (a := R.lower ε) (w := w) (w₀ := w₀)
    (P := P) (hP w) (hP w₀) v
  have hder := T.main.unpacked.1
  have hcmt : ScalarAction w D (fun y q => w.N * driftPhase R.χ (R.g ε) T.p y q) :=
    (hP w).shift (hX w) (hU w)
      (fun y q => xy_smooth (a := uncurry T.p) hder q y)
      (q_smooth (a := uncurry T.p) hder)
  refine ⟨⟨⟨fixP.1,fixP.2,hsl,hB,fun y q => (hg y q).trans (le_max_left _ _),
    fun y q => (hh y q).trans (le_max_right _ _),h.endSign,h.source hv (hP w₀),h.test_regular hv,R.χ,
    fun y q => w.N * driftPhase R.χ (R.g ε) T.p y q,hX w,hcmt,h.range,h.one,?_,?_⟩⟩,h.plateau⟩
  · intro y q
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hk y q) (Nat.cast_nonneg _)
  · intro y q hne
    exact h.active y q (right_ne_zero_of_mul hne)

end
end OnePatch.Angular.Calculus.Realization
