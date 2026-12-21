import ScaleFrame
import ChristoffelOriginal
import PullbackData
import PhaseBuild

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

structure FrameCoordinates (a : Chart μ Ω s β) (S Y : Coef X) (Z : ι → Coef X)
    (u₀ z₀ : ι → ℝ) (y₀ d₀ c M σ δ A : ℝ) : Prop where
  box : PhaseBox a.a (full s β) S Y Z u₀ z₀ y₀ d₀ 12 M σ
  setup : PhaseSetup a S Y Z
  ss : sizeOn Ω S (2*c)
  rr : nearOn Ω s.r 1 (2*c)
  radii : Jet Ω (full s β) 12 s.r M
  realR : Normal.conjugate s.r = s.r
  realU : ∀ i, Normal.conjugate (a.a.u i) = a.a.u i
  realB : ∀ i, Normal.conjugate (a.a.β i) = a.a.β i
  slope : ∀ i, sizeOn Ω (complexSlope a.a i) 1
  beta : ∀ x ∈ Ω, ∑ i, ‖(a.a.β i).val x‖^2 ≤ (2*δ*A)^2

theorem FrameCoordinates.realize (d : FrameCoordinates a S Y Z u₀ z₀ y₀ d₀ c M σ δ A)
    (t : FrameSize ι c M σ q δ h A) :
    ∃ φ φ₀ W, FrameInput a S Y Z u₀ z₀ φ φ₀ W y₀ d₀ c M σ q δ A := by
  obtain ⟨φ,φ₀,v⟩ := d.box.build d.setup q
    (fun x hx => (d.ss x hx).trans (by linarith only [t.hc])) d.slope t.shift t.disp
  exact ⟨φ,φ₀,_,d.box,v.model,d.ss,d.rr,d.radii,d.realR,d.realU,d.realB,d.slope,d.beta,
    v.axial,v.indep,v.phase.radial,v.phase.energy,v.phase.centre,v.phase.identity,rfl⟩

structure FrameSpray (a : Chart μ Ω s β) (Γ : SprayPoly.Gamma X ι) (u₀ : ι → ℝ)
    (d₀ h rank M σ : ℝ) : Prop where
  real : ∀ i k l, Normal.conjugate (Γ i k l) = Γ i k l
  all : ∀ i k l, Jet Ω (full s β) 12 (Γ i k l) M
  small : ∀ (i : ι) (k l : Bool),
    Jet Ω (full s β) 12 (Γ (.inr i) (.inl k) (.inl l)) (M*σ)
  qeq : s.q = SprayPoly.q Γ (SprayPoly.slope a.a.u a.a.β u₀ d₀) d₀
  geq : s.g = SprayPoly.g Γ (SprayPoly.slope a.a.u a.a.β u₀ d₀)
  ceq : s.c = SprayPoly.c Γ (SprayPoly.slope a.a.u a.a.β u₀ d₀) d₀ h rank

variable {Γ : SprayPoly.Gamma X ι} {rank : ℝ}
  (r : FrameInput a S Y Z u₀ z₀ φ φ₀ W y₀ d₀ c M σ q δ A)
  (t : FrameSize ι c M σ q δ h A)

open scoped ContDiff
theorem FrameSpray.of_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E} {F : X →L[ℝ] E} {C N : ℝ}
    {g : SprayPoly.Slot ι → SprayPoly.Slot ι → SprayPoly.Slot ι → E → ℝ}
    {hg : ∀ i k l, ContDiff ℝ ∞ (g i k l)}
    (sc : Pullback.Scale Ω (full s β) z F C σ)
    (b : Pullback.Uniform hg C N) (zero : Pullback.SmallAtOrigin g)
    (price : C^12*N ≤ M) (he : Γ = Pullback.gamma z F g hg)
    (hq : s.q = SprayPoly.q Γ (SprayPoly.slope a.a.u a.a.β u₀ d₀) d₀)
    (hG : s.g = SprayPoly.g Γ (SprayPoly.slope a.a.u a.a.β u₀ d₀))
    (hc : s.c = SprayPoly.c Γ (SprayPoly.slope a.a.u a.a.β u₀ d₀) d₀ h rank) :
    FrameSpray a Γ u₀ d₀ h rank M σ := by
  subst Γ
  obtain ⟨hr,hj,hs⟩ := Pullback.gamma_bounds sc b zero
  exact ⟨hr,fun i k l => (hj i k l).mono price,
    fun i k l => (hs i k l).mono (mul_le_mul_of_nonneg_right price sc.pos),hq,hG,hc⟩

include r t in
theorem FrameInput.data (u : FrameSpray a Γ u₀ d₀ h rank M σ) :
    SprayPoly.Data s β Ω Γ a.a.u a.a.β u₀ d₀ M σ h A :=
  ⟨r.box.hm,r.box.sig,r.box.sig',t.hh,t.hh',t.ha.le,t.ha',r.box.u₀',r.box.d₀',
    r.realU,r.realB,r.uJet t,r.bJet t,r.bTan t,u.real,u.all,u.small⟩

end
end OnePatch.Physical.Geometry

