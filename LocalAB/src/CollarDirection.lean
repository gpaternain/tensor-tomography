import PhysicalResidual
import BoxDirections

namespace OnePatch.Concrete
open Set MeasureTheory Metric Boxes Filter Reflected
open scoped ComplexConjugate
noncomputable section

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- Data on a single complex translation. Only equality of VALUES is requested
on the real diameter. G allows the frozen Gaussian to be arbitrarily large. -/
def LineInput (ι : Type*) [Fintype ι] (c b q L h C T : ℝ) (u : Phase V → ℂ) (v : Phase V) : Prop :=
  Good v ∧
  ∃ (U : Set ℂ) (l : Line (↥(collar V c b)) ι)
      (G : collar V c b → ℝ) (k : ℂ × ↥(collar V c b) → ℂ),
    IsOpen U ∧ closedBall 0 (c/8) ⊆ U ∧ MapsTo (conj : ℂ → ℂ) U U ∧
    (∀ z ∈ U, ‖z‖ ≤ 1/2) ∧ Small l ∧ Continuous G ∧ (∀ x, 0 ≤ G x) ∧ Regular U k ∧
    (∀ y : ℝ, (y:ℂ) ∈ U → ∀ x : collar V c b,
      (Real.exp (-L * ((W l q (y,x)).re + G x)) : ℂ) * k (y,x) =
      u (x.val + y • v)) ∧
    (∀ z ∈ closedBall (0:ℂ) (c/8), ∀ x : collar V c b, ‖k (z,x)‖ ≤ C * Real.exp (T/h))

def loss (ι : Type*) [Fintype ι] (A₀ T : ℝ) := A₀ * cost ι + T + 5*1*A₀ + 1

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {c q : ℝ} (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]

theorem on_lines (hc : 0 < c) (hq : 0 < q) (hq' : ‖q‖ ≤ 1) (hl : Collars.rate q c ≤ 1)
    (A₀ C T : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {h A δ M : ℝ} (hh : 0 < h), A = h*L → A ≤ A₀ →
    0 < δ*A → δ*A ≤ c → 1 ≤ M →
    letI := BoxMass.scaled_haar μ ν hh
    ∀ {Λ : Set (Phase V)} {P : Coef (Phase V)},
      Function.support P.val ⊆ collar V c (δ*A) →
      (∀ x ∈ collar V c (δ*A), ‖P.val x‖ ≤ 1) →
      ∀ (w : Test (BoxMass.scaled μ ν h) Λ),
        (∫ x in outer V c (δ*A), ‖w.val x‖^2 ∂BoxMass.scaled μ ν h) ≤
          (M * Real.exp (-5*Collars.rate q c*L))^2 →
        ∀ (v : Phase V), LineInput ι c (δ*A) q L h C T w.val v → ∀ n : ℕ,
          Nonempty (Residual.Window (Lp ℂ 2 ((BoxMass.scaled μ ν h).comap
            (Subtype.val : collar V c (δ*A) → Phase V)))
            (mult (BoxMass.scaled μ ν h) Λ P) (coord (BoxMass.scaled μ ν h) Λ v) w n
            h (c/8) (loss ι A₀ T) (M * Real.exp (-5*Collars.rate q c*L))) := by
  filter_upwards [uniform_window (ι := ι) (Phase V) (Module.finrank ℝ V) C
    ((μ.prod ν).real (closedOmega V c c 3)) A₀ T] with L hu
  intro h A δ M hh ha hA hb hb' hm
  letI := BoxMass.scaled_haar μ ν hh
  intro Λ P hp hp' w hw v hv n
  obtain ⟨hg,U,l,G,k,hop,hsub,hc₁,hc₂,hs,hG,hn,hk,he,hbig⟩ := hv
  exact hu (u := w) (v := v) (q := q) (lam := Collars.rate q c) l n
    (compact_collar c (δ*A)) hp hp' hop hsub (by positivity) hc₁ hc₂ hs hq' hG hn hk
    hh (Collars.rate_pos hq hc).le hl (le_mul_of_one_le_left (Real.exp_pos _).le hm)
    (ha ▸ hA) he (good_shift hc hb hg) hw (BoxMass.collar_volume μ ν hc.le hh hb') hbig

end
end OnePatch.Concrete
