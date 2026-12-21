import SummedRates
import TailJets
import WeightRows

namespace OnePatch.Physical.Geometry
open Concrete MeasureTheory Curvature Model Perturbation
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω D D' : Set X} {s : Form X ι} {β : ι → X} {w f g : Coef X}
  {n m : ℕ} {x : X} {K L : ℝ}

variable [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  {μ : Measure X} [μ.IsAddHaarMeasure] [Fintype ι] [DecidableEq ι]
  {h A M H ρ τ σ η δ q ε : ℝ}
  {φ W φ₀ : Coef X} {a : Chart μ Ω s β}

omit [MeasurableSpace X] [FiniteDimensional ℝ X] [BorelSpace X] [μ.IsAddHaarMeasure] [Fintype ι] [DecidableEq ι] in
theorem raise_coeff (hf : AxialBlock.Coeff s Ω f K) (h : K ≤ L) : AxialBlock.Coeff s Ω f L :=
  ⟨fun j hj x hx => (hf.radial j hj x hx).trans h,fun x hx => (hf.along x hx).trans h,
   fun x hx => (hf.Y x hx).trans h,fun i x hx => (hf.U i x hx).trans h,
   fun i x hx => (hf.Z i x hx).trans h⟩

omit [FiniteDimensional ℝ X] [BorelSpace X] [μ.IsAddHaarMeasure] [Fintype ι] in
theorem raise_row (hf : RowPhase a.a s φ₀ K) (h : K ≤ L) : RowPhase a.a s φ₀ L :=
  ⟨hf.pos.trans h, fun i x hx => (hf.along i x hx).trans h,
    fun i r hr x hx => (hf.base i r hr x hx).trans h,
    fun i r hr x hx => (hf.Y i r hr x hx).trans h,
    fun i j r hr x hx => (hf.U i j r hr x hx).trans h,
    fun i j r hr x hx => (hf.Z i j r hr x hx).trans h⟩

def commonCap (ι : Type*) [Fintype ι] (M : ℝ) :=
  max (weightC ι M) (tailCap (M+M))

theorem cap_large (ι : Type*) [Fintype ι] (hm : 1 ≤ M) :
    M ≤ commonCap ι M :=
  (le_weightC ι hm).trans (le_max_left _ _)

structure Components (a : Chart μ Ω s β) (φ φ₀ W : Coef X) (h A M ρ σ H : ℝ) : Prop where
  w : WeightData a φ φ₀ W h A M ρ
  t : TailData s β Ω W (M+M) σ h A
  wle : weightC ι M ≤ H
  tle : tailCap (M+M) ≤ H
  b : ∀ i, Jet Ω (tang s) 12 (a.a.β i) (A*M)

variable (a : Chart μ Ω s β) (φ W : Coef X) (hr : Normal.Reality a.frame W)
    (p : Margin H ρ σ τ η h A)
local notation "P" => (costTable μ Ω s W H ρ σ h A)
local notation "E" => (Normal.expansion a φ W hr (Margin.cap0 p) (Margin.capA p) P)


variable (u : Components a φ φ₀ W h A M ρ σ H)
include u

theorem real_components :
    ∀ i, AxialBlock.Coeff s Ω ((E).f i).a ((E).f i).c := by
  intro i
  rw [real_costs a φ W hr p i]
  cases i with
  | inl i =>
    exact raise_coeff (u.w.f (P).b i)
      ((mul_le_mul_of_nonneg_right u.wle p.rho).trans (le_abs_self _))
  | inr i =>
    exact ((u.t.f (μ := μ) (P).c i).mono ((mul_le_mul_of_nonneg_right u.tle
      p.sig).trans (le_abs_self _))).coeff (Set.Subset.refl _) le_rfl

theorem imag_components :
    ∀ i, AxialBlock.Coeff s Ω ((E).g i).a ((E).g i).c := by
  intro i
  rw [imag_costs a φ W hr p i]
  cases i with
  | inl i =>
    exact raise_coeff (u.w.g (P).d i)
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u.wle p.rho) p.ha.le).trans
        (le_abs_self _))
  | inr i =>
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u.tle p.sig)
      (add_nonneg p.ha.le p.hh)
    exact ((u.t.g (μ := μ) (P).e i).mono (h.trans (le_abs_self _))).coeff
      (Set.Subset.refl _) le_rfl

theorem adjoint_components :
    ∀ i, AxialBlock.Coeff s Ω ((E).z i).a ((E).z i).c := by
  intro i
  rw [(adjoint_costs a φ W hr p).1 i]
  cases i with
  | inl i =>
    exact raise_coeff (u.w.z (P).m i) u.wle
  | inr i =>
    have h := (mul_le_mul_of_nonneg_right u.tle p.sig).trans
      (mul_le_of_le_one_right p.cap0 p.sig')
    exact ((u.t.z (μ := μ) (P).r i).mono h).coeff (sub_full s β) le_rfl

theorem original_components :
    ∀ i, AxialBlock.Coeff s Ω ((E).y i).a ((E).y i).c := by
  intro i
  rw [(adjoint_costs a φ W hr p).2 i]
  exact ((u.t.y μ i ((P).y i)).mono u.tle).coeff (sub_full s β) le_rfl

theorem row_components :
    ∀ k i, sizeOn Ω ((a.a.bar k).d ((E).z i).a) (A*τ+η+h) := by
  rintro k (i|i) x hx
  · have hu := (mul_le_mul_of_nonneg_right u.wle p.rho).trans p.weight
    exact (u.w.dz (P).m k i x hx).trans (((mul_le_mul_of_nonneg_left hu p.ha.le).trans
      (le_add_of_nonneg_right p.basic.2.2.2.2)).trans (le_add_of_nonneg_right p.hh))
  · have hu := (mul_le_mul_of_nonneg_right u.tle p.sig).trans p.spray
    have hw := mul_nonneg p.ha.le p.basic.2.2.2.1
    exact (((u.t.z (μ := μ) (P).r i).slopeBar a k).size x hx).trans
      ((hu.trans (le_add_of_nonneg_left hw)).trans (le_add_of_nonneg_right p.hh))

end
end OnePatch.Physical.Geometry

