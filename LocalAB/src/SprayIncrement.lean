import RawBounds

namespace OnePatch.Physical
open Concrete MeasureTheory Curvature Model Perturbation
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {Ω : Set X} {s : Form X ι} {w : Test μ Ω} {h δ B A : ℝ}


variable [DecidableEq ι] [Fintype ι] [FiniteDimensional ℝ X]
  {β : ι → X} {φ₀ : Coef X} {K₀ L₀ q K C e ε τ η A₀ : ℝ}

variable (a : Chart μ Ω s β) (φ W : Coef X)
  (hr : Normal.Reality a.frame W) (hK : 0 ≤ K₀) (hL : 0 ≤ L₀)
  (p : Normal.Prices μ Ω s h A W)
local notation "E" => (Normal.expansion a φ W hr hK hL p)

attribute [local instance] Perturbation.realSpace
set_option maxHeartbeats 2500000

/-- Estimate for the physical spray itself. The subtracted term is the
axial model. Neither small residuals nor a normalization are assumed. -/
theorem spray_increment (b : Coefficients a φ W hr hK hL p K τ η)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hh : 0 < h) (ht : h ≤ 1) (ha : 0 < A)
    (hw : SampleSet s w h δ B) :
    let Pstar := minus (a.frame.U h + block (E).f) (a.frame.V h A φ + block (E).g)
    ‖⟪comm Pstar (physical s μ Ω h A W) w,w⟫_ℂ -
      ⟪comm (minus (a.frame.U h) (a.frame.V h A φ))
        (plus (a.frame.U h) (a.frame.V h A φ)) w,w⟫_ℂ‖ ≤
        2*h*A * (pref K * fee τ η (h/A) B δ) := by
  dsimp only
  rw [(E).identify,(E).modelU,(E).modelV]
  exact form_increment hd hd' hh ht ha hw
    (Normal.expansion_U a φ W hr hK hL p b.k b.u)
    (Normal.expansion_V a φ W hr hK hL p b.t b.S b.v)
    (Normal.expansion_f a φ W hr hK hL p b.f) (Normal.expansion_g a φ W hr hK hL p b.g) b.rates

end
end OnePatch.Physical
