import AngularSpraySplit
import OrderedScale

namespace OnePatch.Angular.Calculus
open Filter
noncomputable section

variable {Ω R D : Type*} [Ring R] [AddCommGroup D]
variable {C : Scale Ω R D} {Y : R} {L : Letters C Y}
    {g h : Grade} {P Q : R}
open MeasureTheory
open scoped RealInnerProductSpace

variable {D' H X E : Type*} [NormedAddCommGroup D'] [InnerProductSpace ℝ D']
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C' : Scale Ω R D'} {L' : Letters C' Y}

structure Identities (C : Scale Ω R D') (w : Ω) (S Y A : R) (v : D')
    (F : Spectrum X E H) (μ : Measure X) (p : ℝ) : Prop where
  energyInt : Integrable F.density μ
  lowInt : Integrable F.low μ
  outInt : Integrable F.out μ
  errInt : Integrable F.err μ
  commInt : Integrable F.comm μ
  energy : (∫ x, F.density x ∂μ) = C.n w 0 0 1 v ^ 2
  low : (∫ x, F.low x ∂μ) = p ^ 2
  out : (∫ x, F.out x ∂μ) = ‖C.act w (S+A) v‖ ^ 2
  err : (∫ x, F.err x ∂μ) = C.n w (-1) 0 0 (C.act w A v) ^ 2
  comm : (∫ x, F.comm x ∂μ) = ⟪C.act w (bracket S Y) v,v⟫
  coercive : 8 * ‖v‖ ^ 2 ≤ C.n w 0 0 1 v ^ 2

theorem Identities.lower {w : Ω} {S A : R} {v : D'} {F : Spectrum X E H}
    {μ : Measure X} {p : ℝ} (i : Identities C' w S Y A v F μ p) :
    C'.n w 0 0 1 v ^ 2 / 2 - (8+(F.N:ℝ))/2 * p ^ 2 ≤
    ‖C'.act w (S+A) v‖ ^ 2 + 8 * C'.n w (-1) 0 0 (C'.act w A v) ^ 2 +
    ⟪C'.act w (bracket S Y) v,v⟫ := by
  have h := F.integrated μ i.energyInt i.lowInt i.outInt i.errInt i.commInt
  rwa [i.energy,i.low,i.out,i.err,i.comm] at h

variable [StarRing R] {u z E₀ G : R}

theorem spray_decay {r r' : Rational R} (h : Half L' u) (a : Dual C')
    (ip : ∀ w v x, a.pair w v x = ⟪v,x⟫) (st : StarLetters L')
    (p : Cutoff L' E₀) (q : FractionData L' z r r')
    (k : Change L' hbGrade P Q) (c : Correction L' r' G)
    (ss : star (transportSymbol r P) = transportSymbol r P) (sy : star Y = -Y)
    (μ : Measure X) :
    let s := transportSymbol r P
    let s' := transportSymbol r' Q
    let A := plus u (residual u E₀ s s' G)
    ∀ᶠ w in C'.along, ∀ v (F : Spectrum X E H) (b K l : ℝ),
      Identities C' w s Y A v F μ b →
      0 ≤ b → 0 ≤ K → (8+(F.N:ℝ))*l^2 ≤ 1 →
      ‖C'.act w (Y+E₀+s'+G) v‖ ≤ K * (1/3)^F.N →
      b ≤ K * (1/3)^F.N + l*‖v‖ →
      ‖v‖ ≤ 3 * K * (1/2)^F.N := by
  intro s s' A
  filter_upwards [spray_energy h a ip st p q k c ss sy] with w hw
  intro v F b K l hi hb hK hl ho ht
  exact decay F.N (norm_nonneg _) hb hK hl
    (hi.coercive.trans (hw v F.N b hi.lower)) ho ht

end
end OnePatch.Angular.Calculus
