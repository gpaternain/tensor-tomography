import BlockLimit
import WeakPatch

namespace OnePatch.Physical.Geometry.Frequency
open MeasureTheory Filter Set Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {O : Set E} {f : E × ℝ → ℂ}

/-- A horizontal operation preserves smooth compact tests and commutes
with multiplication by the frequency window after Fourier transform. -/
structure Action (O : Set E) where
  op : (E × ℝ → ℂ) → E × ℝ → ℂ
  test : ∀ f, Transport.Test (O ×ˢ univ) f → Transport.Test (O ×ˢ univ) (op f)
  pass : ∀ f, Transport.Test (O ×ˢ univ) f → ∀ n, op (probe f n) = probe (op f) n

namespace Action

def unit (O : Set E) : Action O := ⟨id,fun _ h => h,fun _ _ _ => rfl⟩

def compose (a b : Action O) : Action O where
  op f := a.op (b.op f)
  test _ hf := a.test _ (b.test _ hf)
  pass f hf n := by rw [b.pass f hf n, a.pass _ (b.test f hf) n]

def scale (O : Set E) (b : E → ℂ) (hb : ContDiff ℝ ∞ b) : Action O where
  op f p := b p.1 * f p
  test _ hf := hf.mul (hb.comp contDiff_fst)
  pass f _ n := by
    funext p
    have he : Gaussian.test (fun t => b p.1 * f (p.1,t)) p.2 =
        b p.1 * Gaussian.test (fun t => f (p.1,t)) p.2 := by
      rw [Gaussian.test,Gaussian.test,← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _)
    dsimp only [probe,hat]
    rw [he,mul_left_comm]

def horizontal [FiniteDimensional ℝ E] (O : Set E) (v : E) : Action O where
  op f p := fderiv ℝ f p (v,0)
  test _ hf := horizontal_test hf v
  pass _ hf n := funext (fun p => probe_horizontal hf n p v)

end Action

structure Term (O : Set E) where
  horizontal : Action O
  degree : ℕ
  vertical : Bool

def Term.time (a : Term O) (f : E × ℝ → ℂ) :=
  timeBlock a.degree a.vertical (a.horizontal.op f)

def Term.frequency (a : Term O) (f : E × ℝ → ℂ) :=
  freqBlock a.degree a.vertical (a.horizontal.op f)

theorem Term.test (a : Term O) (hf : Transport.Test (O ×ˢ univ) f) :
    Transport.Test (O ×ˢ univ) (a.time f) :=
  timeBlock_test _ _ (a.horizontal.test _ hf)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (m : Measure E) [m.IsAddHaarMeasure] {T : ℝ}
  {ν : Measure ℝ} (d : Gaussian.Data (E →ᵇ ℂ) ν T)
  {k : ℕ} (ht : 0 < T) (ho : m O < ⊤)
  (hw : Integrable (fun η => (Dyadic.weight k η * ‖baseNorm m O d η‖)^2))

include ht ho hw in
theorem Term.limit (a : Term O) (hf : Transport.Test (O ×ˢ univ) f) :
    Tendsto (fun n => ∫ p, a.frequency (probe f n) p * d.K p.2 p.1
      ∂((m.restrict O).prod volume)) atTop (𝓝 (inverseTest m O d (a.time f))) := by
  simp_rw [Term.frequency,a.horizontal.pass f hf]
  exact block_limit m d ht ho hw _ _ (a.horizontal.test _ hf)

end
end OnePatch.Physical.Geometry.Frequency

