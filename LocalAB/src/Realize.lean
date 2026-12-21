import Assembly

namespace OnePatch.Physical
open Concrete MeasureTheory Curvature Model Perturbation
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {Ω : Set X} {s : Form X ι} {w : Test μ Ω} {h δ B A : ℝ}

variable [DecidableEq ι] [Fintype ι] [FiniteDimensional ℝ X]
  {α σ γ κ ν ξ : Type*} [Fintype α] [Fintype σ] [Fintype γ] [Fintype κ] [Fintype ν] [Fintype ξ]
  {β : ι → X} {a : Chart μ Ω s β} {W φ φ₀ : Coef X}
  {q K C e ε τ η A₀ : ℝ}

variable (p : Expansion a φ W h A α σ γ κ ν ξ)

attribute [local instance] Perturbation.realSpace
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 80000

/-- Every field apart from the global pluriharmonicity assertion.
The local curvature lemma supplies the curvature used in coercivity. -/
def prepare (b : Hypotheses p φ₀ δ B K A₀ q τ η ε e C)
    (hw : Upper s β w W h A δ B 1 1) :
    Prepared a.frame a.a α σ γ κ ν ξ C δ q := by
  have hd' := b.hdq.trans (b.hq.trans (by norm_num : (1:ℝ)/100 ≤ 1))
  have hu := unit_bounds (s := s) b.hd hw.norm
  have z := transverse_result p b hw
  exact {
    h := h
    A := A
    w := w
    e := e
    ε := ε
    B := B
    BZ := B/δ
    ρ := A*τ
    φ := φ
    φ₀ := φ₀
    W := W
    S := rowDir μ Ω h s.S
    Z := fun j => rowDir μ Ω h (s.Z j)
    u := p.u
    v := p.v
    f := p.f
    g := p.g
    z := p.z
    y := p.y
    b := smallPart a.a A φ₀
    gaussian := gaussPart a.a q δ A
    d := b.d
    hh := b.hh
    hmax := b.ht
    ha := b.ha
    he := b.he
    small := b.he'
    hc := b.hc
    hd := b.hd
    hdq := b.hdq
    hq := b.hq
    axial := b.axial
    weight := b.weight
    split := fun k => by rw [b.weight];exact gauss_split a.a q δ A φ₀ k
    zMom := fun _ => rfl
    sMom := rfl
    modelU := p.modelU
    modelV := p.modelV
    normalP := p.identify.symm.trans p.normalP
    normalPs := p.normalPs
    symmetricU := p.symU
    symmetricV := p.symV
    skewY := fun x y => by simpa only [neg_neg] using (congrArg Neg.neg (skew s.Y x y)).symm
    skewU := fun k x y => by rw [a.U]; exact skew _ x y
    skewV := fun k x y => by rw [a.V]; exact skew _ x y
    realU := fun k => by rw [a.U]; exact sym_real (b.ru k)
    realV := fun k => by rw [a.V]; exact sym_real (b.rv k)
    norm := hw.norm
    input := hw.jets.base.base
    beta := beta_bound a.a.β (mul_nonneg (mul_nonneg (by norm_num) b.hd.le) b.ha.le) b.beta
    ss := near_est b.small.freeze b.frozen.ss hu.1
    sr := near_est b.small.freeze b.frozen.sr hu.2
    rr := near_est b.small.freeze b.frozen.rr hu.2
    fs := near_est b.small.freeze b.frozen.fs hu.1
    fr := near_est b.small.freeze b.frozen.fr hu.2
    jetsG := b.imag.input hw.jets
    derivativeG := b.imag.regular _ rfl rfl
    rows := z.rows
    jetsP := inputs_Z b.y hw.jets b.hd hd'
    derivativeP := regular_Z b.y
    zs := fun j => commute_D μ Ω (s.Z j) s.S h
    cr := z.cr
    mixed := z.mixed
    formBudget := Or.inr (estimates p b hw.jets)
    imagBudget := b.rates.imag b.small b.hh.le b.ha ((norm_nonneg w).trans hw.jets.base.base)
    rowBudget := z.rowBudget
    zBudget := z.zBudget
  }

def operatorData (b : Hypotheses p φ₀ δ B K A₀ q τ η ε e C)
    (hw : Upper s β w W h A δ B 1 1) (hp : a.a.Pluriharmonic φ₀) :
    OperatorData a.frame a.a α σ γ κ ν ξ C δ q :=
  (prepare p b hw).globalData hp

def localCell (b : Hypotheses p φ₀ δ B K A₀ q τ η ε e C)
    (hw : Upper s β w W h A δ B 1 1) (hp : PluriOn a.a φ₀) :
    Combined.Cell (Test μ Ω) ι C δ q :=
  (prepare p b hw).cell (by
    intro k j x
    let t := prepare p b hw
    rw [t.weight]
    exact real_curvature_on a.a hp b.hd b.ha h q k j x)

end
end OnePatch.Physical
