import FlowPrincipal
import ScaleWeightSetting
import SprayDecay

namespace OnePatch.Angular.Calculus
open MeasureTheory Filter
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000

variable {Ω D E X R : Type*} [Ring R] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace X]


variable [StarRing R] [MeasurableSpace E] [BorelSpace E] {Ψ : ℝ → Type*}
  {F : FourierData (Setting Ψ) D E E X} {act : Setting Ψ → R →+* AddMonoid.End D}
  {Y u E₀ z P Q G : R} {r r' : Rational R}

/-- One threshold on A per radius and weight for all positive integers
N and all tests. The two error estimates are derived. -/
theorem ordered_decay
    {L : Letters (F.scale (Setting.tail Ψ) act Setting.radius Setting.tends
        (fun w => w.positive.le)) Y}
    (ip : ∀ w v x, F.pairing w v x = ⟪v,x⟫) (ap : F.Approx)
    (adj : ∀ w P v x, F.pairing w (act w (star P) v) x = F.pairing w v (act w P x))
    (h : Half L u) (st : StarLetters L)
    (p : Cutoff L E₀) (q : FractionData L z r r')
    (k : Change L hbGrade P Q) (c : Correction L r' G)
    (ss : star (transportSymbol r P) = transportSymbol r P) (sy : star Y = -Y)
    (η : ∀ w, Measurable fun x => (F.mode w x).η)
    (f : ∀ w, Flow F act w Y (transportSymbol r P)) (nf : ∀ w, (f w).N = w.N) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε, ∀ he : 0 < ε, ε < ρ → ∀ ψ : Ψ ε,
      ∃ A₀ : ℝ, 9 ≤ A₀ ∧ ∀ A, A₀ ≤ A → ∀ N, ∀ hn : 1 ≤ N, ∀ hA : 9 ≤ A,
      let w : Setting Ψ := ⟨ε,ψ,A,N,he,hA,hn⟩
      ∀ v (b K l : ℝ), 0 ≤ b → 0 ≤ K → (8+(N:ℝ))*l^2 ≤ 1 →
      (∫ x, (f w).low v x ∂F.μ) ≤ b^2 →
      ‖act w (Y+E₀+transportSymbol r' Q+G) v‖ ≤ K * (1/3)^N →
      b ≤ K * (1/3)^N + l*‖v‖ →
      ‖v‖ ≤ 3 * K * (1/2)^N := by
  let d := F.dual (Setting.tail Ψ) act Setting.radius Setting.tends
    (fun w => w.positive.le) ap adj
  have ae : ∀ᶠ w in Setting.tail Ψ,
      ∀ v (b K l : ℝ), 0 ≤ b → 0 ≤ K → (8+(w.N:ℝ))*l^2 ≤ 1 →
      (∫ x, (f w).low v x ∂F.μ) ≤ b^2 →
      ‖act w (Y+E₀+transportSymbol r' Q+G) v‖ ≤ K * (1/3)^w.N →
      b ≤ K * (1/3)^w.N + l*‖v‖ →
      ‖v‖ ≤ 3 * K * (1/2)^w.N := by
    filter_upwards [spray_energy h d ip st p q k c ss sy] with w hw
    intro v b K l hb hK hl hlow ho ht
    have m := (f w).principal (ip w) v
      (plus u (residual u E₀ (transportSymbol r P) (transportSymbol r' Q) G)) (η w) hlow
    rw [nf] at m
    exact decay w.N (norm_nonneg _) hb hK hl
      ((FourierData.coercive (ip w) v).trans (hw v w.N b m)) ho ht
  exact Setting.uniform ae

end
end OnePatch.Angular.Calculus
