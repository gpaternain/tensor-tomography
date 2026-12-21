import FrameSpray

namespace OnePatch.Physical.Geometry
open Concrete MeasureTheory Curvature Model Perturbation
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω D D' : Set X} {s : Form X ι} {β : ι → X} {w f g : Coef X}
  {n m : ℕ} {x : X} {K L : ℝ}

variable [MeasurableSpace X] {μ : Measure X} [Fintype ι] [DecidableEq ι]
  {h A M H ρ τ σ η δ q ε c R : ℝ}
  {φ W φ₀ S Y : Coef X} {a : Chart μ Ω s β}
  {Z : ι → Coef X} {u₀ z₀ : ι → ℝ} {y₀ d₀ : ℝ}
variable {Γ : SprayPoly.Gamma X ι} {rank : ℝ}
  (r : FrameInput a S Y Z u₀ z₀ φ φ₀ W y₀ d₀ c M σ q δ A)
  (t : FrameSize ι c M σ q δ h A)

def baseCap (ι : Type*) [Fintype ι] (M rank : ℝ) :=
  max (2*M) (max (phaseCost ι (phaseBase ι M)) (SprayPoly.cap ι M rank))

def frameCap (ι : Type*) [Fintype ι] (M rank : ℝ) := commonCap ι (baseCap ι M rank)

theorem base_large (ι : Type*) [Fintype ι] (hm : 1 ≤ M) (rank : ℝ) :
    M ≤ baseCap ι M rank :=
  le_trans (show M ≤ 2*M by linarith) (le_max_left _ _)

theorem frame_large (ι : Type*) [Fintype ι] (hm : 1 ≤ M) (rank : ℝ) :
    1 ≤ frameCap ι M rank := by
  have he := hm.trans (base_large ι hm rank)
  exact he.trans (cap_large ι he)

include r t in
theorem FrameInput.gather (u : FrameSpray a Γ u₀ d₀ h rank M σ) :
    Components a φ φ₀ W h A (baseCap ι M rank) (q+σ) σ (frameCap ι M rank) := by
  have b : 2*M ≤ baseCap ι M rank := le_max_left _ _
  have k : SprayPoly.cap ι M rank ≤ baseCap ι M rank :=
    (le_max_right _ _).trans (le_max_right _ _)
  have ph : phaseCost ι (phaseBase ι M) ≤ baseCap ι M rank :=
    (le_max_left _ _).trans (le_max_right _ _)
  have he : 2 ≤ baseCap ι M rank :=
    le_trans (show 2 ≤ 2*M by linarith only [r.box.hm]) b
  have hb (i : ι) := (r.bTan t i).mono ((mul_comm (2:ℝ) A).trans_le
    (mul_le_mul_of_nonneg_left he t.ha.le))
  obtain ⟨h₁,h₂,h₃⟩ := (r.data t u).original rank u.qeq u.geq u.ceq
  exact components a φ W (r.weights t b ph) r.box.sig r.box.sig'
    (r.radii.mono (base_large ι r.box.hm rank)) r.realR hb
    (fun i => (h₁ i).enlarge k r.box.sig t.ha.le t.hh)
    (fun i => (h₂ i).enlarge k r.box.sig t.ha.le t.hh)
    (fun i => (h₃ i).enlarge k r.box.sig t.ha.le t.hh)

variable [BorelSpace X] [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure]

include r t in
theorem FrameInput.raw_bounds (u : FrameSpray a Γ u₀ d₀ h rank M σ)
    (p : Margin (frameCap ι M rank) (q+σ) σ τ η h A) :
    RawBounds a φ W (r.real t) p.cap0 p.capA
      (costTable μ Ω s W (frameCap ι M rank) (q+σ) σ h A)
      φ₀ δ (cellCost ι (frameCap ι M rank)) (q*c^2) τ η (20400*c) :=
  from_components a φ W (r.real t) p (r.gather t u) r.weight r.beta
    (r.axial.freeze (by linarith only [t.hc]) r.ss r.rr le_rfl)
    (CoordJets.slope_size a (r.phase t).small r.ur r.br).2

end
end OnePatch.Physical.Geometry

