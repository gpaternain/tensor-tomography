import CoordJets
import PhasePolynomial
import PhaseFreeze
import AssembleGeometry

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

def phaseBase (ι : Type*) [Fintype ι] (M : ℝ) :=
  max M (max (energyCost ι 12 M) (denomCost ι 12 M))

structure FrameInput (a : Chart μ Ω s β) (S Y : Coef X) (Z : ι → Coef X)
    (u₀ z₀ : ι → ℝ) (φ φ₀ W : Coef X) (y₀ d₀ c M σ q δ A : ℝ) : Prop where
  box : PhaseBox a.a (full s β) S Y Z u₀ z₀ y₀ d₀ 12 M σ
  axial : AxialInput s Ω S φ
  ss : sizeOn Ω S (2*c)
  rr : nearOn Ω s.r 1 (2*c)
  radii : Jet Ω (full s β) 12 s.r M
  realR : Normal.conjugate s.r = s.r
  realU : ∀ i, Normal.conjugate (a.a.u i) = a.a.u i
  realB : ∀ i, Normal.conjugate (a.a.β i) = a.a.β i
  slope : ∀ i, sizeOn Ω (complexSlope a.a i) 1
  beta : ∀ x ∈ Ω, ∑ i, ‖(a.a.β i).val x‖^2 ≤ (2*δ*A)^2
  axis : Axial (coord μ Ω s.Y) (fun i => coord μ Ω (s.Z i)) φ
  fixed : Independent a.a φ
  radial : Independent a.a s.r
  energy : Independent a.a (cellEnergy S Y Z)
  centre : Independent a.a (cellCentre S Y Z u₀ z₀ y₀ d₀)
  formula : ∀ x ∈ Ω, φ₀.val x = ((s.r.val x)^2 /
    ((denominator a.a (cellCentre S Y Z u₀ z₀ y₀ d₀) u₀ d₀).val x)^4 +
    (q:ℂ)*(penalty a.a s.r (cellEnergy S Y Z)).val x).re
  weight : W = a.a.weight (q*c^2 : ℝ) δ A φ₀

structure FrameSize (ι : Type*) [Fintype ι] (c M σ q δ h A : ℝ) : Prop where
  hc : c ≤ 1/16
  hd : 0 ≤ δ
  hd' : δ ≤ 1
  hh : 0 ≤ h
  hh' : h ≤ 1
  ha : 0 < A
  ha' : A ≤ M
  hq : 0 ≤ q
  small : q + σ ≤ 1
  shift : centreCost ι 12 M * σ ≤ 1/8
  disp : slopeCost ι M * σ ≤ 1/4

namespace FrameInput
variable (r : FrameInput a S Y Z u₀ z₀ φ φ₀ W y₀ d₀ c M σ q δ A)
    (t : FrameSize ι c M σ q δ h A)

include r in
theorem ur (i : ι) : Normal.RealOn Ω (a.a.u i) :=
  fun x _ => congrArg (fun f : Coef X => f.val x) (r.realU i)
include r in
theorem br (i : ι) : Normal.RealOn Ω (a.a.β i) :=
  fun x _ => congrArg (fun f : Coef X => f.val x) (r.realB i)

include r t
theorem phase :
    PhaseData a.a s.r (cellEnergy S Y Z) (cellCentre S Y Z u₀ z₀ y₀ d₀) φ₀ u₀ d₀ q :=
  ⟨⟨fun i => ⟨_,a.U i⟩,fun i => ⟨_,a.V i⟩⟩,r.axial.cell,r.radial,r.energy,r.centre,
    r.box.smallCell (fun x hx => (r.ss x hx).trans (by linarith only [t.hc])) r.slope t.shift t.disp,
    r.formula⟩
theorem real : Normal.Reality a.frame W :=
  CoordJets.reality a (r.phase t) r.ur r.br r.weight
theorem phase_jets :
    Jet Ω (full s β) 12 φ (phaseCost ι (phaseBase ι M)) ∧
    Jet Ω (full s β) 12 (φ₀-φ) (phaseCost ι (phaseBase ι M)*(q+σ)) := by
  have hm : M ≤ phaseBase ι M := le_max_left _ _
  exact phase_estimate _ (r.phase t) (r.box.hm.trans hm) r.box.sig r.box.sig' t.hq
    (r.radii.mono hm) (r.box.energy.mono ((le_max_left _ _).trans (le_max_right _ _)))
    (fun i => (r.box.b i).mono hm) (r.box.s.mono hm)
    (fun x hx => (r.ss x hx).trans (by linarith only [t.hc]))
    (r.box.denom.mono (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) r.box.sig)) r.axial.identity
theorem uJet (i : ι) : Jet Ω (full s β) 12 (a.a.u i) 1 :=
  CoordJets.u_full a (CoordJets.slope_size a (r.phase t).small r.ur r.br).1 i
theorem bJet (i : ι) : Jet Ω (full s β) 12 (a.a.β i) (2*M) :=
  CoordJets.beta_full a r.box.hm t.ha' (CoordJets.beta_size a t.ha.le t.hd t.hd' r.beta) i
theorem bTan (i : ι) : Jet Ω (tang s) 12 (a.a.β i) (2*A) :=
  CoordJets.beta_tang a t.ha.le (CoordJets.beta_size a t.ha.le t.hd t.hd' r.beta) i
theorem weights (hm : 2*M ≤ R) (hp : phaseCost ι (phaseBase ι M) ≤ R) :
    WeightData a φ φ₀ W h A R (q+σ) := by
  have hl : M ≤ R := by linarith only [hm,r.box.hm]
  have ht := add_nonneg t.hq r.box.sig
  obtain ⟨h₁,h₂⟩ := r.phase_jets t
  exact ⟨r.box.hm.trans hl,t.ha.le,t.ha'.trans hl,t.hh,t.hh',ht,t.small,r.axial.cell,r.axis,
    r.fixed,h₁.mono hp,h₂.mono (mul_le_mul_of_nonneg_right hp ht),CoordJets.weight_dc a r.weight,
    fun i => (r.uJet t i).mono (r.box.hm.trans hl),fun i => (r.bJet t i).mono hm⟩
end FrameInput

end
end OnePatch.Physical.Geometry

