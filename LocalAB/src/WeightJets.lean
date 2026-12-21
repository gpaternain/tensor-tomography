import JetBounds
import WeightPrice

/-! Full jets of the scalar and first-order weight corrections.
The reference need only be slope-independent on the open cell.
The Gaussian drops out before taking any derivatives of the coefficients. -/
namespace OnePatch.Physical.Geometry
open Concrete MeasureTheory Curvature Model Perturbation Normal Complex
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] {μ : Measure X} {Ω : Set X} {s : Form X ι} {β : ι → X}
  [DecidableEq ι] {a : Chart μ Ω s β} {φ φ₀ W : Coef X} {h A M ρ : ℝ}

structure WeightData (a : Chart μ Ω s β) (φ φ₀ W : Coef X) (h A M ρ : ℝ) : Prop where
  hm : 1 ≤ M
  ha : 0 ≤ A
  ha' : A ≤ M
  hh : 0 ≤ h
  hh' : h ≤ 1
  hr : 0 ≤ ρ
  hr' : ρ ≤ 1
  openΩ : IsOpen Ω
  axial : Axial (coord μ Ω s.Y) (fun i => coord μ Ω (s.Z i)) φ
  indep : Independent a.a φ
  main : Jet Ω (full s β) 12 φ M
  extra : Jet Ω (full s β) 12 (φ₀-φ) (M*ρ)
  w : ∀ x ∈ tang s, dc x W = dc x φ₀
  u : ∀ i, Jet Ω (full s β) 12 (a.a.u i) M
  b : ∀ i, Jet Ω (full s β) 12 (a.a.β i) M

namespace WeightData
variable (p : WeightData a φ φ₀ W h A M ρ)
include p

theorem diff {x : X} (hx : x ∈ tang s) :
    Jet Ω (full s β) 11 (dc x W - dc x φ) (M*ρ) := by
  rw [p.w x hx, ← map_sub]
  exact p.extra.deriv (sub_full s β hx)

theorem all {x : X} (hx : x ∈ tang s) : Jet Ω (full s β) 11 (dc x W) (M+M) := by
  have small := (p.diff hx).mono (mul_le_of_le_one_right (zero_le_one.trans p.hm) p.hr')
  simpa only [sub_add_cancel] using small.add (p.main.deriv (sub_full s β hx))

theorem y : Jet Ω (full s β) 11 (dc s.Y W) (M*ρ) := by
  have hy : dc s.Y φ = 0 := p.axial.1
  simpa only [hy,sub_zero] using p.diff (tangY s)

theorem zed (i : ι) : Jet Ω (full s β) 11 (dc (s.Z i) W) (M*ρ) := by
  have hz : dc (s.Z i) φ = 0 := p.axial.2 i
  simpa only [hz,sub_zero] using p.diff (tangZ s i)

variable [Fintype ι]

theorem realJet :
    Jet Ω (full s β) 3 (aReal s a.frame A W) (A*(weightP ι M*ρ)) := by
  have yT := (((p.all (tangT s)).lower (by decide : 3 ≤ 11)).mul
    (p.y.lower (by decide))).scale ((A:ℂ)^2)
  rw [norm_pow,norm_real,Real.norm_of_nonneg p.ha] at yT
  have hz (i : ι) : Jet Ω (full s β) 3 ((A:ℂ) • (a.frame.β i * dc (s.Z i) W))
      (A * (2^3*M*(M*ρ))) :=
    (((p.b i).lower (by decide : 3 ≤ 12)).mul ((p.zed i).lower (by decide))).realScale A p.ha
  have hsum := Jet.sum (C := fun _ => A * (2^3*M*(M*ρ))) hz
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  exact (yT.add hsum).mono (WeightPrice.real ι p.hm p.ha p.ha' p.hr)

theorem imagJet :
    Jet Ω (full s β) 3 (aImag s a.frame h A φ W) (A*(weightP ι M*ρ)) := by
  have yT := ((p.y.deriv (sub_full s β (tangT s))).lower
    (by decide : 3 ≤ 10)).scale (-I*(h:ℂ))
  rw [norm_mul,norm_neg,norm_I,one_mul,norm_real,Real.norm_of_nonneg p.hh] at yT
  have hs := ((((p.diff (tangS s)).lower (by decide : 3 ≤ 11)).neg).add yT).realScale A p.ha
  have hz (i : ι) : Jet Ω (full s β) 3 ((A:ℂ) • -(a.frame.u i * dc (s.Z i) W))
      (A * (2^3*M*(M*ρ))) :=
    (((p.u i).lower (by decide : 3 ≤ 12)).mul ((p.zed i).lower (by decide))).neg.realScale A p.ha
  have hsum := Jet.sum (C := fun _ => A * (2^3*M*(M*ρ))) hz
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  exact (hs.add hsum).mono (WeightPrice.imag ι p.hm p.ha p.hr p.hh')

end WeightData
end
end OnePatch.Physical.Geometry
