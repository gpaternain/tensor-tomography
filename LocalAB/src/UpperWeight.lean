import OrderedChoice
import ScaleFrame
import PhaseBuild

/-! The upper cutoff estimate needs derivatives of the weight only
along T, Y and U, with at most three more T derivatives. The mass
estimate also uses Z. None of these differentiate the Gaussian.
The common domain below can be larger than the lower-estimate cell. -/
namespace OnePatch.Physical.Geometry
open Concrete MeasureTheory Curvature Complex
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Λ : Set X} {s : Form X ι} {W : Coef X} {C δ A : ℝ}

def ShiftBound (s : Form X ι) (Λ : Set X) (W : Coef X) (A C : ℝ) : Prop :=
  ∀ v ∈ tang s, weightDeriv Λ s.T v W A C

theorem ShiftBound.weight (p : ShiftBound s Λ W A C) (hc : 0 ≤ C) :
    WeightBounds s Λ W A C :=
  ⟨hc,p _ (tangT s),p _ (tangY s),fun j => p _ (tangU s j)⟩

theorem ShiftBound.first (p : ShiftBound s Λ W A C) {x : X} (hx : x ∈ Λ)
    {v : X} (hv : v ∈ tang s) :
    ‖I * (A:ℂ) * partialD v W.val x‖ ≤ C := by
  rw [norm_mul,norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs]
  have he := p v hv 0 (by decide) x hx
  rw [pow_zero,Module.End.one_apply] at he
  exact he

def graphShift (ι : Type*) [Fintype ι] (C : ℝ) :=
  Real.sqrt (C^2 + Fintype.card ι * C^2)

theorem ShiftBound.graph [Fintype ι] (p : ShiftBound s Λ W A C)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) {x : X} (hx : x ∈ Λ) :
    ‖CoreNorm.correction δ A s.Y s.Z W x‖ ≤ graphShift ι C := by
  have hy := p.first hx (tangY s)
  have hs (j : ι) :
      ‖(δ:ℂ) * (I * (A:ℂ) * partialD (s.Z j) W.val x)‖ ^ 2 ≤ C ^ 2 := by
    rw [norm_mul,norm_real,Real.norm_of_nonneg hd]
    exact pow_le_pow_left₀ (mul_nonneg hd (norm_nonneg _))
      ((mul_le_of_le_one_left (norm_nonneg _) hd').trans (p.first hx (tangZ s j))) _
  apply Real.le_sqrt_of_sq_le
  rw [CoreNorm.correction,WithLp.prod_norm_sq_eq_of_L2,
    WithLp.equiv_symm_fst,WithLp.equiv_symm_snd,PiLp.norm_sq_eq_of_L2]
  apply add_le_add (pow_le_pow_left₀ (norm_nonneg _) hy _)
  have he := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hs j)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  exact he

variable [MeasurableSpace X] {μ : Measure X} [Fintype ι] [DecidableEq ι]
  {β : ι → X} {a : Chart μ Λ s β}
  {M σ q c d₀ y₀ h : ℝ} {S Y φ φ₀ : Coef X} {Z : ι → Coef X} {u₀ z₀ : ι → ℝ}

/-- Only these hypotheses are required on the ambient set Λ. In
particular the lower-estimate bound |β| ≤ 2δA is not needed there. -/
structure UpperFrame (a : Chart μ Λ s β) (S Y : Coef X) (Z : ι → Coef X)
    (u₀ z₀ : ι → ℝ) (φ φ₀ W : Coef X) (y₀ d₀ c M σ q δ A : ℝ) : Prop where
  box : PhaseBox a.a (full s β) S Y Z u₀ z₀ y₀ d₀ 12 M σ
  phase : PhaseData a.a s.r (cellEnergy S Y Z) (cellCentre S Y Z u₀ z₀ y₀ d₀) φ₀ u₀ d₀ q
  model : ∀ x ∈ Λ, φ.val x = ((s.r.val x ^ 2 / (1-S.val x)^4).re:ℂ)
  ss : sizeOn Λ S (1/2)
  radial : Jet Λ (full s β) 12 s.r M
  weight : W = a.a.weight (q*c^2 : ℝ) δ A φ₀
  big : A ≤ M
  pos : 0 ≤ q
  small : q + σ ≤ 1
  hp : 0 ≤ A

theorem FrameInput.upper (r : FrameInput a S Y Z u₀ z₀ φ φ₀ W y₀ d₀ c M σ q δ A)
    (t : FrameSize ι c M σ q δ h A) :
    UpperFrame a S Y Z u₀ z₀ φ φ₀ W y₀ d₀ c M σ q δ A :=
  ⟨r.box,r.phase t,r.axial.identity,fun x hx => (r.ss x hx).trans (by linarith only [t.hc]),
    r.radii,r.weight,t.ha',t.hq,t.small,t.ha.le⟩

theorem PhaseResult.upper (r : PhaseResult a S Y Z u₀ z₀ y₀ d₀ φ φ₀ q)
    (b : PhaseBox a.a (full s β) S Y Z u₀ z₀ y₀ d₀ 12 M σ)
    (hs : sizeOn Λ S (1/2)) (hr : Jet Λ (full s β) 12 s.r M)
    (hw : W = a.a.weight (q*c^2 : ℝ) δ A φ₀) (ha : A ≤ M) (hq : 0 ≤ q)
    (hs' : q + σ ≤ 1) (hp : 0 ≤ A) :
    UpperFrame a S Y Z u₀ z₀ φ φ₀ W y₀ d₀ c M σ q δ A :=
  ⟨b,r.phase,r.model.identity,hs,hr,hw,ha,hq,hs',hp⟩

def upperCost (ι : Type*) [Fintype ι] (M : ℝ) :=
  M * (phaseCost ι (phaseBase ι M) + phaseCost ι (phaseBase ι M))

namespace UpperFrame
variable (r : UpperFrame a S Y Z u₀ z₀ φ φ₀ W y₀ d₀ c M σ q δ A)
include r

theorem shift : ShiftBound s Λ W A (upperCost ι M) := by
  have hm : M ≤ phaseBase ι M := le_max_left _ _
  obtain ⟨h₁,h₂⟩ := phase_estimate _ r.phase (r.box.hm.trans hm) r.box.sig r.box.sig' r.pos
    (r.radial.mono hm) (r.box.energy.mono ((le_max_left _ _).trans (le_max_right _ _)))
    (fun i => (r.box.b i).mono hm) (r.box.s.mono hm) r.ss
    (r.box.denom.mono (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) r.box.sig)) r.model
  have hu := (h₂.mono (mul_le_of_le_one_right h₁.pos r.small)).add h₁
  rw [sub_add_cancel] at hu
  intro v hv j hj x hx
  rw [CoordJets.weight_dc a r.weight v hv,abs_of_nonneg r.hp]
  have hy := (hu.deriv (sub_full s β hv)).iter (sub_full s β (tangT s))
    (hj.trans (by decide)) x hx
  exact mul_le_mul r.big hy (norm_nonneg _) (zero_le_one.trans r.box.hm)

theorem weightBounds : WeightBounds s Λ W A (upperCost ι M) := by
  have hc := zero_le_one.trans r.box.hm
  have he := zero_le_one.trans (phaseCost_one ι (r.box.hm.trans
    (show M ≤ phaseBase ι M from le_max_left _ _)))
  exact r.shift.weight (mul_nonneg hc (add_nonneg he he))

end UpperFrame

theorem FrameInput.weightBounds (r : FrameInput a S Y Z u₀ z₀ φ φ₀ W y₀ d₀ c M σ q δ A)
    (t : FrameSize ι c M σ q δ h A) :
    WeightBounds s Λ W A (upperCost ι M) := (r.upper t).weightBounds

end
end OnePatch.Physical.Geometry
