import KForce
import PMTube

/-! Joint control of the two weighted patches for polynomial slope data.
The degree enters only after the spray scale and weights are fixed. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Real OnePatch.Packets
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6500
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
variable {Ψ : ℝ → Type*} {C : Coefficients E Ψ}
    {U : (Family E Ψ)ˣ} {P F χ D : Family E Ψ}

open OnePatch.Midpoint Metric
variable {p : ℕ} [Measure.IsAddHaarMeasure (volume : Measure (ℝ × E))]
  {J : (Family E Ψ)ˣ}

/-- No input involving analytic regularity, growth of high derivatives,
exponential approximation or Fourier coefficients is required. -/
theorem degree_tube_germ (b : OrthonormalBasis (Fin p) ℝ E)
    (W : PatchWeights E U J)
    (h : Shift C (conjugate U))
    (hp : Cutoff C.letters (χ*P))
    (hc : Correction C.letters (shifted (conjugate U)) (χ*conjugate U F))
    (hP : filterOp E Ψ * P * recoverOp E Ψ = P+F)
    (hχ : χ * ↑U = ↑U * χ) (hD : bracket (transport E Ψ+χ*P) ↑U = ↑U * D) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε, ∀ he : 0 < ε, ε < ρ → ∀ ψ : Ψ ε,
      ∀ c M L G : ℝ, 0 < c → ∃ A₀ : ℝ, 9 ≤ A₀ ∧ ∀ A, A₀ ≤ A →
      ∀ (m : ℕ) (u f g : Test E) (S : Set E) [IsFiniteMeasure (volume.restrict S)] (K r : ℝ),
      0 ≤ K → 0 < r → (∀ᶠ N : ℕ in atTop, ∀ hn : 1 ≤ N, ∀ hA : 9 ≤ A,
        let w : Setting Ψ := ⟨ε,ψ,A,N,he,hA,hn⟩
        Nonempty (DegreePatch m W w P χ D u f g S c M L G K) ∧
        ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r, W.p w y (slopeFrame b x) = 0) →
      PhysicalGerm b u r := by
  have ht : 0 < log 2 / 2 := half_pos (log_pos (by norm_num))
  obtain ⟨d,hd,_,rate⟩ := single_weight_rate (E := E) (Ψ := Ψ) ht (by linarith)
  obtain ⟨ρ,hρ,t⟩ := patch_decay h hp hc hP hχ hD
  refine ⟨ρ,hρ,?_⟩
  intro ε he hε ψ c M L G hc'
  obtain ⟨A₁,h₁,j⟩ := t ε he hε ψ c M L hc'
  let R := 4 * (Module.finrank ℝ E : ℝ) * G^2
  refine ⟨max A₁ R,h₁.trans (le_max_left _ _),?_⟩
  intro A hA m u f g S _ K r hK hr data
  obtain ⟨ha,hg⟩ := max_le_iff.mp hA
  have hsq : R ≤ A^2 := hg.trans (by nlinarith [h₁.trans ha])
  let w₀ : Setting Ψ := ⟨ε,ψ,A,1,he,h₁.trans ha,le_rfl⟩
  obtain ⟨H,hH,l⟩ := j A ha u S (degreeCost m w₀ u f g K)
  apply physical_error_germ (U := U) (A := A) (J := 2^8*H) b u hd ht hr
  filter_upwards [data,eventually_ge_atTop 1] with N hN hn
  let w : Setting Ψ := ⟨ε,ψ,A,N,he,h₁.trans ha,hn⟩
  obtain ⟨⟨a⟩,hflat⟩ := hN hn (h₁.trans ha)
  have hu : Separator U w := physical_separator W.main W.dp w G a.bound hsq
  have hj : Separator J w := physical_separator W.ends W.dj w G a.endBound hsq
  refine ⟨w,rfl,rfl,fun v x hx y hy => (W.main w).plateau v y _ (hflat x hx y hy),
    rate w U u H hH hu ?_⟩
  apply l N hn (h₁.trans ha) (W.p w) (W.g w) a.slope a.support ((W.main w).matches u)
  rw [degreeCost_eq m w₀ w rfl]
  exact a.forcing_le hK hu hj

end
end OnePatch.Angular.Calculus.Realization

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
variable {n : ℕ}

/-- All tube conditions refer to the classical equation, and only require
polynomiality of degree at most m as a germ in the individual slope fibre. -/
structure DegreeTube (m : ℕ) (b : OrthonormalBasis (Fin n) ℝ E) (χ : ℝ × E → E → ℝ)
    (g : ℝ × E → E → E) (a : ℝ × E → E → ℝ)
    (T : TubePhases E) (u : (ℝ × E) × E → ℂ) (r : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  compact : HasCompactSupport u
  collar : ∃ s : ℝ, s < 1/4 ∧ ∀ y : ℝ × E, ∀ q, s < |y.1| → u (y,q) = 0
  pos : 0 < r
  plateau : ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r, T.p y (slopeFrame b x) = 0
  background : HasCompactSupport (fun z : (ℝ × E) × E => T.p z.1 z.2 + 10)
  sign : ∀ y q, T.p y q ≤ 0
  endSign : ∀ y q, T.j y q ≤ 0
  range : ∀ y q, χ y q ∈ Set.Icc (0:ℝ) 1
  one : ∀ y q, T.p y q ≠ -10 → χ y q = 1
  active : ∀ y q, driftPhase χ g T.p y q ≠ 0 → T.p y q ≤ T.j y q
  polynomial : ∀ y q, T.p y q ≠ -10 →
    PolynomialSlope m (driftSource χ g a (curry u)) y q
  regular : ∀ y q, T.j y q ≠ -10 → PolynomialSlope m (curry u) y q

theorem DegreeTube.realize {m : ℕ} {b : OrthonormalBasis (Fin n) ℝ E} {χ : ℝ × E → E → ℝ}
    {g : ℝ × E → E → E} {a : ℝ × E → E → ℝ} {T : TubePhases E}
    {u : (ℝ × E) × E → ℂ} {r : ℝ} (h : DegreeTube m b χ g a T u r) :
    ∃ v : Test E, physical v = curry u ∧ (PhysicalGerm b v r → HolomorphicSlope b u r) := by
  obtain ⟨v,hv⟩ := physical_preimage u h.smooth h.compact h.collar
  have hv' : physical v = curry u := funext fun y => funext fun q => hv y q
  refine ⟨v,hv',?_⟩
  unfold PhysicalGerm
  rw [hv']
  exact id

end
end OnePatch.Angular.Calculus.Realization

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
variable {n m : ℕ}

variable {b : OrthonormalBasis (Fin n) ℝ E} {χ : ℝ × E → E → ℝ}
    {g : ℝ × E → E → E} {a : ℝ × E → E → ℝ} {T : TubePhases E}
    {u : (ℝ × E) × E → ℂ} {r : ℝ}

theorem DegreeTube.source (h : DegreeTube m b χ g a T u r)
    {v : Test E} (hv : physical v = curry u) (hP : DriftAction w P g a)
    (y : ℝ × E) (q : E) (hq : T.p y q ≠ -10) :
    PolynomialSlope m (physical (action w (Realization.transport E Ψ + P) v)) y q := by
  apply (h.polynomial y q hq).congr
  have ht : ∀ᶠ z in 𝓝 q, T.p y z ≠ -10 :=
    ((q_smooth (a := uncurry T.p) T.main.unpacked.1 y).continuous.continuousAt).eventually_ne hq
  filter_upwards [ht] with z hz
  change physical (action w (Realization.transport E Ψ) v + action w P v) y z = _
  rw [physical_add,Pi.add_apply,Pi.add_apply,spacetime_transport,hP,hv]
  rw [driftSource,h.one y z hz,Complex.ofReal_one,one_mul]

theorem DegreeTube.test_regular (h : DegreeTube m b χ g a T u r) {v : Test E}
    (hv : physical v = curry u) (y : ℝ × E) (q : E) (hq : T.j y q ≠ -10) :
    PolynomialSlope m (physical v) y q := by
  rw [hv]
  exact h.regular y q hq

end
end OnePatch.Angular.Calculus.Realization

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
theorem LocalSpray.holomorphic_polynomial (R : LocalSpray E ι) (b : OrthonormalBasis (Fin n) ℝ E) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε, 0 < ε → ε < ρ →
      ∀ (m : ℕ) (T : TubePhases E) (u : (ℝ × E) × E → ℂ) (r : ℝ),
        DegreeTube m b R.χ (R.g ε) (R.lower ε) T u r → HolomorphicSlope b u r := by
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
  obtain ⟨ρ,hρ,main⟩ := degree_tube_germ (Ψ := Ω) (P := P) (χ := X)
    (F := F) (D := D) (C := physicalCoefficients E Ω) (U := U) (J := J) b W
    (physical_shift (U := U) (p := p) hp hU)
    hE.cutoff hE.correction hE.identity comm hd
  refine ⟨ρ,hρ,?_⟩
  intro ε he hε m T u r h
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
  refine t A le_rfl m v f g (ball (0 : E) B) K r hK h.pos ?_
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
