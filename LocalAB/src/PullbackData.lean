import PullbackGamma
import CoordJets

/-! Assembly of the Christoffel and slope bounds. -/
namespace OnePatch.Physical.Geometry.Pullback
open Concrete Set
open scoped ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Ω D : Set X} {z : Y} {L : X →L[ℝ] Y} {f : Coef Y}
  {n : ℕ} {M C σ : ℝ}

open SprayPoly MeasureTheory
variable {ι : Type*} [MeasurableSpace X] {μ : Measure X} [DecidableEq ι] [Fintype ι]
    {s : Form X ι} {β : ι → X} {u₀ : ι → ℝ} {d₀ A h δ K : ℝ}
    {g : Slot ι → Slot ι → Slot ι → Y → ℝ}
    {hg : ∀ i k l, ContDiff ℝ ∞ (g i k l)}

theorem data (a : Chart μ Ω s β)
    (p : Scale Ω (full s β) z L C σ)
    (b : Uniform hg C M) (h₀ : SmallAtOrigin g)
    (hk : C^12*M ≤ K) (hh : 0 ≤ h) (hh' : h ≤ 1) (ha : 0 ≤ A) (ha' : A ≤ K)
    (hc : ∀ i, ‖u₀ i‖ ≤ K*σ) (hr : ‖d₀‖ ≤ K*σ)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hu : ∀ i, sizeOn Ω (a.a.u i) 1)
    (hb : ∀ x ∈ Ω, ∑ i, ‖(a.a.β i).val x‖^2 ≤ (2*δ*A)^2)
    (hu' : ∀ i, Normal.conjugate (a.a.u i) = a.a.u i)
    (hb' : ∀ i, Normal.conjugate (a.a.β i) = a.a.β i) :
    Data s β Ω (gamma z L g hg) a.a.u a.a.β u₀ d₀ K σ h A := by
  have he := CoordJets.beta_size a ha hd hd' hb
  have h1 := (one_le_mul_of_one_le_of_one_le (one_le_pow₀ p.cap) b.big).trans hk
  obtain ⟨r,j,w⟩ := gamma_bounds p b h₀
  exact ⟨h1,p.pos,p.small,hh,hh',ha,ha',hc,hr,hu',hb',CoordJets.u_full a hu,
    CoordJets.beta_full a h1 ha' he,CoordJets.beta_tang a ha he,r,
    fun i k l => (j i k l).mono hk,
    fun i k l => (w i k l).mono (mul_le_mul_of_nonneg_right hk p.pos)⟩

end
end OnePatch.Physical.Geometry.Pullback
