import ExpansionBounds
import Increment

namespace OnePatch.Physical
open Concrete MeasureTheory Curvature Model Perturbation
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {Ω : Set X} {s : Form X ι} {w : Test μ Ω} {h δ B A : ℝ}


variable [DecidableEq ι] [Fintype ι] [FiniteDimensional ℝ X]
  {β : ι → X} {φ₀ : Coef X} {K₀ L₀ q K C e ε τ η A₀ : ℝ}

/-- The index set used for the adjoint rows depends only on the dimension index. -/
abbrev StarIndex (ι : Type*) :=
  (Bool × Bool) ⊕ ((i : Normal.TailIdx ι) × Bool × Normal.Path (Normal.degree i.2))

variable (a : Chart μ Ω s β) (φ W : Coef X)
  (hr : Normal.Reality a.frame W) (hK : 0 ≤ K₀) (hL : 0 ≤ L₀)
  (p : Normal.Prices μ Ω s h A W)
local notation "E" => (Normal.expansion a φ W hr hK hL p)

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000

/-- Only pointwise coefficient and numerical bounds for the form estimate. -/
structure Coefficients (K τ η : ℝ) : Prop where
  k : 1 ≤ K₀
  u : ∀ i, AxialBlock.Coeff s Ω (a.a.u i) K₀
  t : AxialBlock.Coeff s Ω ((A:ℂ) • dc s.T φ) L₀
  S : AxialBlock.Coeff s Ω (-((A:ℂ) • dc s.S φ)) L₀
  v : ∀ i, AxialBlock.Coeff s Ω (a.a.β i) L₀
  f : ∀ i, AxialBlock.Coeff s Ω ((E).f i).a ((E).f i).c
  g : ∀ i, AxialBlock.Coeff s Ω ((E).g i).a ((E).g i).c
  rates : Rates s (E).u (E).v (E).f (E).g (Normal.df p) (Normal.dg p) A K τ η

/-- Local coefficient data before choosing the smallness and remainder constants. -/
structure RawBounds (φ₀ : Coef X) (δ K q τ η ε : ℝ) : Prop where
  form : Coefficients a φ W hr hK hL p K τ η
  axial : Axial (coord μ Ω s.Y) (fun i => coord μ Ω (s.Z i)) φ
  weight : W = a.a.weight q δ A φ₀
  beta : ∀ x ∈ Ω, ∑ i, ‖(a.a.β i).val x‖^2 ≤ (2*δ*A)^2
  frozen : Freeze s Ω φ ε
  z : ∀ i, AxialBlock.Coeff s Ω ((E).z i).a ((E).z i).c
  y : ∀ i, AxialBlock.Coeff s Ω ((E).y i).a ((E).y i).c
  coord : ∀ i, sizeOn Ω (a.a.Bstar i) 1
  row : RowPhase a.a s φ₀ τ
  dz : ∀ k i, sizeOn Ω ((a.a.bar k).d ((E).z i).a) (A*τ+η+h)
  zmax : ∀ i, ((E).z i).c ≤ K
  ymax : ∀ i, ((E).y i).c ≤ K

def Budgets (ι : Type*) [DecidableEq ι] [Fintype ι] (K B A₀ δ τ η ε e C : ℝ) : Prop :=
  0 ≤ C ∧ Small K τ η B δ ε e C ∧
  rowFactor (Fintype.card ι) (Fintype.card (StarIndex ι)) K B * (A₀*τ+η) ≤ e ∧
  rowFactor (Fintype.card ι) (Fintype.card (StarIndex ι)) K B * A₀ ≤ C ∧
  1 + Fintype.card ι * (A₀ * (A₀ * τ * B)) ≤ C ∧
  (Fintype.card ι:ℝ) * (Fintype.card (Normal.Index ι) * (K*(B/δ))) ≤ C

def assemble (b : RawBounds a φ W hr hK hL p φ₀ δ K q τ η ε)
    (hh : 0 < h) (ht : h ≤ 1) (ha : 0 < A) (ha' : A ≤ A₀) (hd : 0 < δ) (hdq : δ ≤ q)
    (hq : q ≤ 1/100) (he : 0 ≤ e) (he' : e ≤ 1/200)
    (hs : Budgets ι K B A₀ δ τ η ε e C) :
    Hypotheses E φ₀ δ B K A₀ q τ η ε e C := by
  have hτ := b.form.rates.weight
  have hη := b.form.rates.spray
  exact {
    df := Normal.df p
    dg := Normal.dg p
    d := fun _ _ => A*τ+η+h
    hh := hh
    ht := ht
    ha := ha
    ha' := ha'
    hd := hd
    hdq := hdq
    hq := hq
    he := he
    he' := he'
    hc := hs.1
    axial := b.axial
    weight := b.weight
    ru := fun i => Normal.RealOn.partialD hr.openΩ hr.phase (s.U i)
    rv := fun i => Normal.RealOn.partialD hr.openΩ hr.phase (β i)
    beta := b.beta
    frozen := b.frozen
    modelU := Normal.expansion_U a φ W hr hK hL p b.form.k b.form.u
    modelV := Normal.expansion_V a φ W hr hK hL p b.form.t b.form.S b.form.v
    real := Normal.expansion_f a φ W hr hK hL p b.form.f
    imag := Normal.expansion_g a φ W hr hK hL p b.form.g
    rates := b.form.rates
    small := hs.2.1
    z := Normal.expansion_z a φ W hr hK hL p b.z
    y := Normal.expansion_y a φ W hr hK hL p b.y
    lightZ := Normal.expansion_lightZ a φ W hr hK hL p
    coord := b.coord
    row := b.row
    dz := b.dz
    dpos := fun _ _ => by positivity
    dmax := fun _ _ => le_rfl
    zmax := b.zmax
    ymax := b.ymax
    rowSmall := hs.2.2.1
    rowC := hs.2.2.2.1
    crC := hs.2.2.2.2.1
    zC := hs.2.2.2.2.2
  }

end
end OnePatch.Physical
