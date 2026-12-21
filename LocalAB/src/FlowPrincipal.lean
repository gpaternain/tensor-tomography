import FlowSpectrum

namespace OnePatch.Angular.Calculus
open MeasureTheory Filter
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000

variable {Ω D E X R : Type*} [Ring R] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace X]


variable {F : FourierData Ω D E E X} {act : Ω → R →+* AddMonoid.End D}
    {w : Ω} {Y S : R} (h : Flow F act w Y S)

omit [InnerProductSpace ℝ E] in
theorem FourierData.coercive (ip : ∀ u v, F.pairing w u v = ⟪u,v⟫) (v : D) :
    8 * ‖v‖ ^ 2 ≤ ‖F.lift w 0 0 1 v‖ ^ 2 := by
  have a := F.pair_integrable w v v
  rw [← real_inner_self_eq_norm_sq,← ip,FourierData.pairing,← integral_const_mul,F.norm_squared]
  apply integral_mono (a.const_mul _) (F.weighted_integrable ..)
  intro z
  dsimp only
  rw [real_inner_self_eq_norm_sq, Mode.energy]
  have e := (F.mode w z).mass_ge
  have p := (F.mode w z).mass_pos
  exact mul_le_mul_of_nonneg_right (e.trans (le_add_of_nonneg_right (by positivity))) (sq_nonneg _)

def Flow.low (v : D) (z : X) : ℝ :=
  if ‖(F.mode w z).η‖ ≤ h.s then ‖F.data w v z‖ ^ 2 else 0

variable [MeasurableSpace E] [BorelSpace E]

theorem Flow.principal (ip : ∀ u v, F.pairing w u v = ⟪u,v⟫)
    (v : D) (A : R) (hm : Measurable fun z => (F.mode w z).η) {b : ℝ}
    (hl : (∫ z, h.low v z ∂F.μ) ≤ b ^ 2) :
    ‖F.lift w 0 0 1 v‖ ^ 2 / 2 - (8 + (h.N:ℝ)) / 2 * b^2 ≤
      ‖act w (S+A) v‖^2 + 8 * ‖F.lift w (-1) 0 0 (act w A v)‖^2 +
        ⟪act w (bracket S Y) v,v⟫ := by
  let e := act w A v
  have eq : (h.spec v e).low = h.low v := by
    funext z
    simp only [Spectrum.low,Flow.low,spec,h.origin]
  have hi : Integrable (h.low v) F.μ := by
    have a := F.pair_integrable w v v
    simp only [real_inner_self_eq_norm_sq] at a
    exact a.indicator (measurableSet_le hm.norm (measurable_const (a := h.s)))
  refine F.principal_integral w (h.spec v e) ip v _ e _ ?_ (fun z => (h.origin v z).symm)
    (fun _ => rfl) ?_ (h.comm v e) (eq.symm ▸ hi) (by rwa [eq])
  · intro z
    obtain ⟨n,s,k⟩ := h.params z
    simp only [Spectrum.m,spec,B_zero,Mode.mass,Mode.B,slopeB,Mode.freq_sq,n,s,k,
      true_and,and_self]
  · intro z
    rw [map_add]
    change F.data w (act w S v + e) z = _
    rw [map_add,Pi.add_apply,← h.origin (act w S v), (h.sym v e z).eq_of_nhds]
    rfl

end
end OnePatch.Angular.Calculus
