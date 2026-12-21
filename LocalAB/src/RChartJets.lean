import RChartSlots
import RChartWide

/-! Uniform spray bounds for all rescaled centres. The price is paid
once on a fixed compact ball before choosing the small scales. -/
namespace OnePatch.Physical.Geometry.Contour.BoxFrame
open Recenter Boxes Concrete Set Metric MeasureTheory NormalTail
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000

variable {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {a c M σ h m : ℝ} {E : ι → V} {e : V →ₗ[ℝ] (ι → ℝ)} {A : Acceleration V}

/-- The actual rescaled coefficients in the slot convention of the physical spray. -/
def gamma (E : ι → V) (e : V →ₗ[ℝ] (ι → ℝ)) (hA : ContDiff ℝ ∞ A) (i : Index V a) :
    SprayPoly.Gamma (Phase V) ι :=
  Pullback.gamma (origin i) (linear i) (symbols A E e) (smooth_symbols hA)

theorem gamma_eval {hA : ContDiff ℝ ∞ A} (i : Index V a) (x : Phase V)
    (j k l : SprayPoly.Slot ι) :
    (gamma E e hA i j k l).val x = (symbols A E e j k l (complexPlace i x).1 : ℂ) := rfl

variable [Fintype ι]

structure Control (E : ι → V) (e : V →ₗ[ℝ] (ι → ℝ)) (hA : ContDiff ℝ ∞ A) (M : ℝ) : Prop where
  big : 4 ≤ M
  zero : ∀ u v, (A 0 u v).2 = 0
  bound : ∃ N, Pullback.Uniform (g := symbols A E e) (smooth_symbols hA) 1 N ∧ N ≤ M

theorem control (E : ι → V) (e : V →ₗ[ℝ] (ι → ℝ)) (hA : ContDiff ℝ ∞ A)
    (h₀ : ∀ u v, (A 0 u v).2 = 0) :
    ∃ M₀ : ℝ, ∀ M ≥ M₀, Control E e hA M := by
  obtain ⟨N,hN⟩ := Pullback.uniform (g := symbols A E e) (smooth_symbols hA) 1
  exact ⟨max 4 N,fun _ h => ⟨(le_max_left _ _).trans h,h₀,N,hN,(le_max_right _ _).trans h⟩⟩

variable [DecidableEq ι] [MeasurableSpace V]
    {μ : Measure (Phase V)} {hA : ContDiff ℝ ∞ A}

theorem Control.spray (b : Control E e hA M) (o : Ortho E e) (i : Index V a)
    (hc : c ≤ 1/200) (hσ : 0 < σ) (hσ' : σ ≤ 1) (ha : a ≤ 1/100) (hs : 2*a < σ^2) :
    FrameSpray (cell o μ c (gamma E e hA i) i h m) (gamma E e hA i)
      (e i.val.2.2.2.1) (depth a i.val) h m M σ := by
  obtain ⟨N,hN,hM⟩ := b.bound
  have hb : ∀ v ∈ full (cellForm E e (gamma E e hA i) i h m) (imag E), ‖v‖ ≤ 1 := o.bounded
  exact FrameSpray.of_affine (NormalTail.scale hb ha hc hσ hσ' hs i)
    hN (NormalTail.small b.zero) (by simpa using hM) rfl rfl rfl rfl

end
end OnePatch.Physical.Geometry.Contour.BoxFrame
