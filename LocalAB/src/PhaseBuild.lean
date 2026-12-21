import PhaseExtensions
import PhaseFreeze

/-! The sheared coordinates supply smooth phases with global axial
independence and the required local identities. -/
namespace OnePatch.Physical.Geometry
open Concrete Set MeasureTheory Complex
open scoped ComplexConjugate ContDiff
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω : Set X} {f g v r S : Coef X}

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000
open Model

variable [MeasurableSpace X] {μ : Measure X} [DecidableEq ι] [Fintype ι]
  {s : Form X ι} {β : ι → X} {a : Chart μ Ω s β}
  {Y φ φ₀ : Coef X} {Z : ι → Coef X} {u₀ z₀ : ι → ℝ}
  {y₀ d₀ q M σ c ε : ℝ}

structure PhaseResult (a : Chart μ Ω s β) (S Y : Coef X) (Z : ι → Coef X)
    (u₀ z₀ : ι → ℝ) (y₀ d₀ : ℝ) (φ φ₀ : Coef X) (q : ℝ) : Prop where
  phase : PhaseData a.a s.r (cellEnergy S Y Z) (cellCentre S Y Z u₀ z₀ y₀ d₀) φ₀ u₀ d₀ q
  model : AxialInput s Ω S φ
  axial : Axial (coord μ Ω s.Y) (fun i => coord μ Ω (s.Z i)) φ
  indep : Independent a.a φ

structure PhaseSetup (a : Chart μ Ω s β) (S Y : Coef X) (Z : ι → Coef X) : Prop where
  cell : IsOpen Ω
  sr : dc s.S s.r = 0
  ds : dc s.S S = 1
  ts : dc s.T S = 0
  ar : Axial (coord μ Ω s.Y) (fun i => coord μ Ω (s.Z i)) s.r
  axial : Axial (coord μ Ω s.Y) (fun i => coord μ Ω (s.Z i)) S
  qr : Quiet s β s.r
  qs : Quiet s β S
  qy : Quiet s β Y
  qz : ∀ i, Quiet s β (Z i)

theorem PhaseSetup.build (p : PhaseSetup a S Y Z) (q : ℝ)
    (hs : sizeOn Ω S (1/2))
    (small : SmallCell a.a (cellCentre S Y Z u₀ z₀ y₀ d₀) u₀ d₀) :
    ∃ φ φ₀, PhaseResult a S Y Z u₀ z₀ y₀ d₀ φ φ₀ q := by
  have ht : Straight a.a := ⟨fun i => ⟨_, a.U i⟩,fun i => ⟨_, a.V i⟩⟩
  have h := coord_quiet u₀ z₀ y₀ d₀ p.qs p.qy p.qz
  obtain ⟨φ₀,hp⟩ := phase_extension q small ht p.cell (p.qr.indep a)
    (h.1.indep a) (h.2.indep a)
  obtain ⟨φ,hφ,hd⟩ := axial_extension s.r hs
  have hax : AxialInput s Ω S φ := ⟨p.cell,p.ds,p.ts,p.sr,hφ⟩
  have hi : Quiet s β φ := fun i =>
    ⟨hd _ (p.qr i).1 (p.qs i).1,hd _ (p.qr i).2 (p.qs i).2⟩
  exact ⟨φ,φ₀,hp,hax,⟨hd _ p.ar.1 p.axial.1,fun i => hd _ (p.ar.2 i) (p.axial.2 i)⟩,
    hi.indep a⟩

theorem PhaseBox.build (b : PhaseBox a.a (full s β) S Y Z u₀ z₀ y₀ d₀ 12 M σ)
    (p : PhaseSetup a S Y Z) (q : ℝ) (hs : sizeOn Ω S (1/8))
    (hb : ∀ i, sizeOn Ω (complexSlope a.a i) 1)
    (hc₁ : centreCost ι 12 M * σ ≤ 1/8) (hc₂ : slopeCost ι M * σ ≤ 1/4) :
    ∃ φ φ₀, PhaseResult a S Y Z u₀ z₀ y₀ d₀ φ φ₀ q :=
  p.build q (fun x hx => (hs x hx).trans (by norm_num)) (b.smallCell hs hb hc₁ hc₂)

end
end OnePatch.Physical.Geometry
