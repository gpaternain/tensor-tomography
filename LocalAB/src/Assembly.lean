import FrameData
import RowCertificate
import Prepared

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

/-- A decomposition of the physical operator, independent of the input
test. The model blocks, both perturbations and the adjoint all use one
frame. No estimates for commutators are fields of this record. -/
structure Expansion (a : Chart μ Ω s β) (φ W : Coef X) (h A : ℝ)
    (α σ γ κ ν ξ : Type*) [Fintype α] [Fintype σ] [Fintype γ] [Fintype κ]
    [Fintype ν] [Fintype ξ] where
  u : α → Mon μ Ω s h
  v : σ → Mon μ Ω s h
  f : γ → Mon μ Ω s h
  g : κ → Mon μ Ω s h
  z : ν → Mon μ Ω s h
  y : ξ → Mon μ Ω s h
  modelU : a.frame.U h = D (coord μ Ω s.S) h + block u
  modelV : a.frame.V h A φ = block v
  identify : physical s μ Ω h A W = plus (a.frame.U h + block f) (a.frame.V h A φ + block g)
  normalP : physical s μ Ω h A W = D (coord μ Ω s.S) h + block y
  normalPs : minus (a.frame.U h + block f) (a.frame.V h A φ + block g) =
    D (coord μ Ω s.S) h + block z + zPart a.a (fun j => rowDir μ Ω h (s.Z j))
  symU : Sym (a.frame.U h + block f)
  symV : Sym (a.frame.V h A φ + block g)

variable (p : Expansion a φ W h A α σ γ κ ν ξ)

structure Hypotheses (φ₀ : Coef X) (δ B K A₀ q τ η ε e C : ℝ) where
  df : γ → ℝ
  dg : κ → ℝ
  d : ι → ν → ℝ
  hh : 0 < h
  ht : h ≤ 1
  ha : 0 < A
  ha' : A ≤ A₀
  hd : 0 < δ
  hdq : δ ≤ q
  hq : q ≤ 1/100
  he : 0 ≤ e
  he' : e ≤ 1/200
  hc : 0 ≤ C
  axial : Axial (coord μ Ω s.Y) (fun i => coord μ Ω (s.Z i)) φ
  weight : W = a.a.weight q δ A φ₀
  ru : ∀ i x, x ∈ Ω → conj ((dc (s.U i) W).val x) = (dc (s.U i) W).val x
  rv : ∀ i x, x ∈ Ω → conj ((dc (β i) W).val x) = (dc (β i) W).val x
  beta : ∀ x ∈ Ω, ∑ i, ‖(a.a.β i).val x‖^2 ≤ (2*δ*A)^2
  frozen : Freeze s Ω φ ε
  modelU : ∀ i, ModelMon s (p.u i)
  modelV : ∀ i, ModelMon s (p.v i)
  real : Pert s p.f df
  imag : Pert s p.g dg
  rates : Rates s p.u p.v p.f p.g df dg A K τ η
  small : Small K τ η B δ ε e C
  z : ∀ i, SmoothMon s (p.z i)
  y : ∀ i, SmoothMon s (p.y i)
  lightZ : ∀ i, light s h (p.z i).X.op
  coord : ∀ i, sizeOn Ω (a.a.Bstar i) 1
  row : RowPhase a.a s φ₀ τ
  dz : ∀ k i, sizeOn Ω ((a.a.bar k).d (p.z i).a) (d k i)
  dpos : ∀ k i, 0 ≤ d k i
  dmax : ∀ k i, d k i ≤ A*τ+η+h
  zmax : ∀ i, (p.z i).c ≤ K
  ymax : ∀ i, (p.y i).c ≤ K
  rowSmall : rowFactor (Fintype.card ι) (Fintype.card ν) K B * (A₀*τ+η) ≤ e
  rowC : rowFactor (Fintype.card ι) (Fintype.card ν) K B * A₀ ≤ C
  crC : 1 + Fintype.card ι * (A₀ * (A₀ * τ * B)) ≤ C
  zC : (Fintype.card ι:ℝ) * (Fintype.card ξ * (K*(B/δ))) ≤ C

variable (b : Hypotheses p φ₀ δ B K A₀ q τ η ε e C)

include b in
theorem estimates (hw : SampleSet s w h δ B) :
    ∃ r t l : ℝ,
      Estimate (T := coord μ Ω s.T) w h (a.frame.U h) (block p.g) r ∧
      Estimate (T := coord μ Ω s.T) w h (block p.f) (a.frame.V h A φ) t ∧
      Estimate (T := coord μ Ω s.T) w h (block p.f) (block p.g) l ∧
      4*ε + (r+t+l)/A ≤ e + C*(h/A) := by
  have hd' := b.hdq.trans (b.hq.trans (by norm_num : (1:ℝ)/100 ≤ 1))
  have hu := model_price b.hd hd' hw b.modelU b.imag
  have hv := model_price b.hd hd' hw b.modelV b.real
  have hh := first_price (rowDir μ Ω h s.S) rfl rfl hw b.imag
  obtain ⟨r,hr,hr'⟩ := hh.add hu
  obtain ⟨t,ht,ht'⟩ := hv.flip
  obtain ⟨l,hl,hl'⟩ := pair_block b.hd hd' hw b.real b.imag
  rw [p.modelU,p.modelV]
  refine ⟨r,t,l,hr,ht,hl,?_⟩
  exact (add_le_add le_rfl (div_le_div_of_nonneg_right
    (add_le_add (add_le_add hr' ht') hl') b.ha.le)).trans
    (b.rates.scaled b.small b.real b.imag b.hh.le b.ha)

include b in
theorem transverse_result (hw : Upper s β w W h A δ B 1 1) :
    RowResult a.a s p.z p.y W φ₀ w b.d q δ B τ A e C :=
  row_result b.hh b.ha b.ha' b.hd hw a.U a.V a.fb b.z b.lightZ b.coord b.dpos b.dz
    b.row b.rates.pos b.zmax b.ymax b.rates.spray b.dmax b.rowSmall b.rowC b.crC b.zC

end
end OnePatch.Physical
