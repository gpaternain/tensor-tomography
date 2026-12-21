import RGaussNorm

/-! Direct transfer to the low energy in the concrete slab test space.
The raw and attenuated tests are linked through one mixed profile each. -/

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory MeasureTheory.Measure Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
variable {Ψ : ℝ → Type*}


structure PhysicalMatch (f : ℝ × E → E → ℂ) (v : Test E) : Prop extends Matches f v where
  contSlope : ∀ y, Continuous (f y)
  intSlope : ∀ y, Integrable (f y)
  intFourier : ∀ y, Integrable (analysis (f y))
  bounded : ∀ y, ∃ D, ∀ x, ‖f y x‖ ≤ D
  physical : Integrable (fun z : (ℝ × E) × E => ‖f z.1 z.2‖^2) (volume.prod volume)
  spectral : Integrable (fun z : (ℝ × E) × E => ‖analysis (f z.1) z.2‖^2) (volume.prod volume)

theorem lowEnergy_gaussian (w : Setting Ψ) {C M L B : ℝ}
    {S : Set E} [IsFiniteMeasure (volume.restrict S)] {K : E → ℂ} (hk : CutKernel K)
    (hC : 0 < C) (ha : 15*C ≤ w.A^2) (ha' : 9 * loss K C M L 1 ≤ w.A^2)
    {p : ℝ × E → E → ℝ} {g : ℝ × E → E → E} {f : ℝ × E → E → ℂ}
    (hd : ∀ y, SlopeCutoff (p y) (g y) C M L)
    (he : ∀ y z, z ∉ S → p y z = -10 ∧ g y z = 0)
    {u v : Test E} (hu : PhysicalMatch f u)
    (hv : PhysicalMatch (fun y => attenuate (p y) w.N (f y)) v)
    (hB : 0 ≤ B) (k : ℕ)
    (hlow : (∫ z : Phase E, if ‖z.2.2‖ ≤ 4 * s w then ‖rep u z‖ ^ 2 else 0)
      ≤ B * (1/16)^w.N)
    (hall : ‖u‖ ^ 2 ≤ B * (w.N:ℝ)^k) :
    ∃ b l : ℝ, 0 ≤ b ∧ (8+(w.N:ℝ))*l^2 ≤ 1 ∧ lowEnergy w v ≤ b^2 ∧
      b ≤ rateConst S C M B k * (1/3)^w.N + l*‖v‖ := by
  have hA : 0 < w.A := lt_of_lt_of_le (by norm_num) w.large
  obtain ⟨hl,heq⟩ := hu.toMatches.restricted (4 * s w) hu.spectral
  have hband := band_int_of_profile (V := fun y => attenuate (p y) w.N (f y)) (s w) hv.spectral
  have hve := hv.toMatches.physical_le hv.contSlope hv.intSlope hv.intFourier hv.spectral hv.physical
  have hlow' : (∫ y, lowMass (4*(w.A*w.N)) (f y)) ≤ B * (1/16)^w.N := heq.trans_le hlow
  have hall' : (∫ y, fullMass (f y)) ≤ B * (w.N:ℝ)^k :=
    (hu.toMatches.full_eq hu.spectral).trans_le hall
  have hm : Integrable (fun y => fullMass (f y)) volume := hu.spectral.integral_prod_left
  obtain ⟨b,l,h₁,h₂,h₃,h₄⟩ := parameter_low (volume : Measure (ℝ × E))
    (p := p) (g := g) (f := f) (S := S) (C := C) (M := M) (L := L) (A := w.A)
    (n := w.N) (B := B) (v := ‖v‖) hk w.count hC hA ha ha' hd he hu.contSlope hu.intSlope
    hu.intFourier hu.bounded hl hm hv.physical hband hB k hlow' hall' (norm_nonneg v) hve
  exact ⟨b,l,h₁,h₂,(hv.toMatches.low_eq w hband).symm.trans_le h₃,h₄⟩

end
end OnePatch.Angular.Calculus.Realization
