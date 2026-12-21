import GraphDual
import FourierIntegrated
import FourierTest

namespace OnePatch.Angular.Calculus
open Filter
noncomputable section

variable {Ω R D : Type*} [Ring R] [AddCommGroup D]
variable {C : Scale Ω R D} {Y : R} {L : Letters C Y}
    {g h : Grade} {P Q : R}
open MeasureTheory
open scoped ContDiff
attribute [local instance 101] secondCountableTopologyEither_of_left
set_option maxHeartbeats 1800000

variable {Z E H : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H]

/-- Vertical Fourier realization at each parameter. -/
structure Slices (C : Scale Ω R D) (μ : Measure Z)
    (u : D → Z → E → H) where
  N : Ω → ℕ
  κ : Ω → Z → ℝ
  s : Ω → Z → ℝ
  t : Z → ℝ
  hk : ∀ p₀, Measurable (κ p₀)
  hs : ∀ p₀, Measurable (s p₀)
  ht : Measurable t
  range : ∀ p₀, ∀ᵐ z ∂μ, 1 ≤ s p₀ z ∧ |t z| ≤ 1/4 ∧ 0 ≤ κ p₀ z
  measurable : ∀ v, StronglyMeasurable (Function.uncurry (u v))
  integrable : ∀ v, ∀ᵐ z ∂μ, Integrable (u v z)
  finite : ∀ p₀ (b j : ℤ) v, Integrable
    (slopeEnergy (N p₀) ((b:ℝ)+1/2) j (κ p₀) (s p₀) t (u v)) (μ.prod volume)
  formula : ∀ p₀ (b j : ℤ) v, C.n p₀ b j 0 v ^ 2 =
    ∫ y, slopeEnergy (N p₀) ((b:ℝ)+1/2) j (κ p₀) (s p₀) t (u v) y ∂μ.prod volume

variable {u : D → Z → E → H}

theorem Slices.coefficient (F : Slices C μ u) {r : ℕ}
    {c : Ω → Z → ℂ} {a : Ω → Z → E → ℂ}
    (mul : ∀ p₀ v z q, u (C.act p₀ P v) z q = (c p₀ z + a p₀ z q) • u v z q)
    (hm : ∀ p₀, StronglyMeasurable (fun y : Z × E => c p₀ y.1 + a p₀ y.1 y.2))
    {S : Set E} (hS : IsCompact S)
    (ha : ∀ m : ℕ, ∃ B : ℝ, ∀ᶠ p₀ in C.along, ∀ᵐ z ∂μ,
      ‖c p₀ z‖ ≤ B*C.size p₀^r ∧ ContDiff ℝ ∞ (a p₀ z) ∧ tsupport (a p₀ z) ⊆ S ∧
      ∀ n ≤ m, ∀ q ∈ S, ‖iteratedFDeriv ℝ n (a p₀ z) q‖ ≤ B*C.size p₀^r) :
    Vertical C 0 r P := by
  intro b j
  obtain ⟨B,f⟩ := ha (momentOrder E ((b:ℝ)+1/2) j)
  let K := slopeMultiplierSq ((b:ℝ)+1/2) j B B S
  have hK : 0 ≤ K := by unfold K slopeMultiplierSq; positivity
  refine ⟨Real.sqrt K,Real.sqrt_nonneg _,?_⟩
  filter_upwards [f] with p₀ hp₀
  intro v
  have h := (integrated_slope_multiplier (F.N p₀) ((b:ℝ)+1/2) j (F.hk p₀) (F.hs p₀) F.ht
    (F.range p₀) hS (hm p₀) hp₀ (F.measurable v) (F.integrable v) (F.finite p₀ b j v)).2
  rw [slopeMultiplierSq_scale, ← F.formula] at h
  rw [sub_zero]
  apply le_of_sq_le_sq _ (mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (C.pos _) _)) (C.nn ..))
  rw [mul_pow,mul_pow,Real.sq_sqrt hK,F.formula,
      show u (C.act p₀ P v) = _ from funext fun z => funext fun q => mul p₀ v z q]
  exact h

end
end OnePatch.Angular.Calculus
