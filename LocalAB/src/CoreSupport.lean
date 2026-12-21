import PeakChoice
namespace OnePatch.Physical.Geometry
open Recenter Set MeasureTheory Boxes Filter CoreNorm Concrete
noncomputable section

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {c A₀ T : ℝ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {q δ d B J : ℝ}
  (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]

set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000


variable {a C K C₁ K₁ K₂ rank M σ₀ τ η : ℝ} {s : Signals V}

variable {H : ℝ} {W : Type*} [NormedAddCommGroup W]

/-- Unweighted, positive-frequency covering, with the frequency
Jacobian but without an exponential weight. -/
def Cover (μ : Measure (Coord V)) (s : Signals V) (a c δ : ℝ) (f : ℝ → W) : Prop :=
  ∃ (l₀ n : ℕ) (A D : ℝ), 0 ≤ A ∧ 0 ≤ D ∧ ∀ l : ℕ, l₀ ≤ l →
    let r := (2 : ℝ)^l
    ∃ i : Fin n → Index V a, (∀ t, L 0 (i t) ≤ A * r^2) ∧
      (∫ η in Icc r (2*r), ‖f η‖^2) ≤
        D * r * ∑ t, ∫ x in Q V (c/100), s.energy a δ (i t).val x ∂μ

omit [μ.IsAddHaarMeasure] in
theorem Cover.interior {f : ℝ → W} (hv : Cover μ s a c δ f) (b : Family μ s a c δ C T) :
    Growth.Interior b.boxes f := by
  obtain ⟨l₀,n,A,D,hA,hD,u⟩ := hv
  refine ⟨l₀,n,A,D,hA,hD,?_⟩
  intro l hl r
  obtain ⟨i,hi,le⟩ := u l hl
  refine ⟨i,hi,?_⟩
  simp_rw [b.data_int]
  exact le

variable (p : NoPeaks μ ν ι c q δ d B K₁ T rank M σ₀)
    (hc : c ≤ 1/20000000) (ha : 0 < a) (ha' : a ≤ 1/100)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (ht : 0 < T)
    (g : CoreGrowth s a c H T) (r : Realizes μ ν ι s a c q δ d B K C₁ K₁ K₂ T rank M σ₀)

include p hc ha ha' hd hd' ht g r

theorem shells {f : ℝ → W} (hf : Continuous f)
    (he : ∀ η, ‖f (-η)‖ = ‖f η‖) (hv : Cover μ s a c δ f) :
    ∃ (k : ℕ) (P : ℝ), ∀ l : ℕ, (∫ η in Dyadic.shell l, ‖f η‖^2) ≤ P * ((2:ℝ)^l)^k := by
  letI := index_nonempty V ha
  obtain ⟨C,b,R₀,hC,x⟩ := control μ ν p hc ha' hd hd' g r
  exact Growth.shells_of_eventual b.boxes b.hc ht.le x hf he (hv.interior μ b)

theorem support [NormedSpace ℂ W] [CompleteSpace W] {ν₀ : Measure ℝ} [SFinite ν₀]
    (v : Gaussian.Data W ν₀ T)
    (he : ∀ η, ‖v.K (-η)‖ = ‖v.K η‖) (hv : Cover μ s a c δ v.K) :
    ∃ k : ℕ, ∀ ψ : ℝ → ℂ, Integrable ψ → Continuous ψ →
      (∀ t, ψ t ≠ 0 → 2*T ≤ |t|) →
      Integrable (fun η => (‖Gaussian.test ψ η‖ / Dyadic.weight k η)^2) →
      (∫ η, Gaussian.test ψ η • v.K η) = 0 := by
  letI := index_nonempty V ha
  obtain ⟨C,b,R₀,hC,x⟩ := control μ ν p hc ha' hd hd' g r
  exact Growth.support_of_eventual v b.boxes b.hc ht x he (hv.interior μ b)

end
end OnePatch.Physical.Geometry

