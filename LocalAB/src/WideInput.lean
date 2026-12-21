import WideCoordinates
import NarrowChart

/-! Both domains use one choice of phase and one spray. The real
coordinate identities control the inner radius and imaginary width
on Ω₂, separately from the outer estimates on Λ. -/
namespace OnePatch.Physical.Geometry
open Concrete MeasureTheory Curvature Complex Boxes Set
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [Fintype ι] [DecidableEq ι]
  {μ : Measure (Phase V)} {Λ : Set (Phase V)} {s : Form (Phase V) ι}
  {β : ι → Phase V} {a : Chart μ Λ s β}
  {S Y φ φ₀ W : Coef (Phase V)} {Z : ι → Coef (Phase V)}
  {u₀ z₀ : ι → ℝ} {y₀ d₀ c M σ q δ A h rank : ℝ} {e : V → ι → ℝ}
  {Γ : SprayPoly.Gamma (Phase V) ι}

structure WideInput (a : Chart μ Λ s β) (S Y : Coef (Phase V)) (Z : ι → Coef (Phase V))
    (u₀ z₀ : ι → ℝ) (y₀ d₀ c M σ δ A : ℝ) (e : V → ι → ℝ) : Prop where
  coords : BoxCoordinates a S Y Z e
  box : PhaseBox a.a (full s β) S Y Z u₀ z₀ y₀ d₀ 12 M σ
  setup : PhaseSetup a S Y Z
  radii : Jet Λ (full s β) 12 s.r M
  realR : Normal.conjugate s.r = s.r
  realU : ∀ i, Normal.conjugate (a.a.u i) = a.a.u i
  realB : ∀ i, Normal.conjugate (a.a.β i) = a.a.β i
  hc : 0 ≤ c
  contains : omega V c (δ*A) 3 ⊆ Λ
  ss : sizeOn Λ S (1/8)
  rr : nearOn Λ s.r 1 1
  slope : ∀ i, sizeOn Λ (complexSlope a.a i) 1
  imag : ∀ i, sizeOn Λ (a.a.β i) 2

namespace WideInput
variable (r : WideInput a S Y Z u₀ z₀ y₀ d₀ c M σ δ A e)
    (t : FrameSize ι c M σ q δ h A)
local notation "Ω₂" => (omega V c (δ*A) 2)

/-- A convenient sufficient size criterion on an enlarged domain. -/
theorem of_seven (u : BoxCoordinates a S Y Z e)
    (b : PhaseBox a.a (full s β) S Y Z u₀ z₀ y₀ d₀ 12 M σ)
    (p : PhaseSetup a S Y Z) (hr : Jet Λ (full s β) 12 s.r M)
    (hR : Normal.conjugate s.r = s.r) (hu : ∀ i, Normal.conjugate (a.a.u i) = a.a.u i)
    (hv : ∀ i, Normal.conjugate (a.a.β i) = a.a.β i)
    (hc : 0 ≤ c) (_ha : 0 ≤ A) (h₃ : omega V c (δ*A) 3 ⊆ Λ)
    (h₇ : Λ ⊆ omega V c (δ*A) 7)
    (h₁ : 7*c ≤ 1/8) (_h₂ : 7*δ ≤ 2) (h₄ : 7*(δ*A) ≤ 1/2) :
    WideInput a S Y Z u₀ z₀ y₀ d₀ c M σ δ A e := by
  refine ⟨u,b,p,hr,hR,hu,hv,hc,h₃,fun _ hx => (u.scalar hx (h₇ hx)).trans h₁,?_,?_,?_⟩
  · exact fun _ hx => (u.radius hx (h₇ hx)).trans (by linarith only [h₁])
  · exact fun i _ hx => (u.slope hx (h₇ hx) i).trans (by linarith only [h₁,h₄])
  · exact fun i _ hx => (u.imag hx (h₇ hx) i).trans
      (by linarith only [h₄])

/-- The fixed-width domain accommodates complex slope translations
independently of the possibly very small lower-estimate width δA. -/
theorem of_fixed (u : BoxCoordinates a S Y Z e)
    (b : PhaseBox a.a (full s β) S Y Z u₀ z₀ y₀ d₀ 12 M σ)
    (p : PhaseSetup a S Y Z) (hr : Jet Λ (full s β) 12 s.r M)
    (hR : Normal.conjugate s.r = s.r) (hu : ∀ i, Normal.conjugate (a.a.u i) = a.a.u i)
    (hv : ∀ i, Normal.conjugate (a.a.β i) = a.a.β i)
    (hc : 0 ≤ c) (h₃ : omega V c (δ*A) 3 ⊆ Λ)
    (h₇ : Λ ⊆ omega V c c 7) (h₁ : 7*c ≤ 1/8) :
    WideInput a S Y Z u₀ z₀ y₀ d₀ c M σ δ A e := by
  have outer : Λ ⊆ omega V c (c*1) 7 := by rwa [mul_one]
  refine ⟨u,b,p,hr,hR,hu,hv,hc,h₃,fun _ hx => (u.scalar hx (outer hx)).trans h₁,?_,?_,?_⟩
  · exact fun _ hx => (u.radius hx (outer hx)).trans (by linarith only [h₁])
  · exact fun i _ hx => (u.slope hx (outer hx) i).trans (by linarith only [h₁])
  · exact fun i _ hx => (u.imag hx (outer hx) i).trans (by linarith only [h₁])

include r t

theorem realize :
    ∃ φ φ₀ W : Coef (Phase V), PhaseResult a S Y Z u₀ z₀ y₀ d₀ φ φ₀ q ∧
      W = a.a.weight (q*c^2 : ℝ) δ A φ₀ := by
  obtain ⟨φ,φ₀,hp⟩ := r.box.build r.setup q r.ss r.slope t.shift t.disp
  exact ⟨φ,φ₀,_,hp,rfl⟩

theorem inner : Ω₂ ⊆ Λ := (omega_in_three r.hc t.hd t.ha.le (by norm_num)).trans r.contains

theorem mass : omega V c (δ*A) 1 ∪ outer V c (δ*A) ⊆ Λ := by
  apply Set.union_subset _ (Set.diff_subset.trans r.contains)
  exact (omega_in_three r.hc t.hd t.ha.le (by norm_num)).trans r.contains

theorem lower (p : PhaseResult a S Y Z u₀ z₀ y₀ d₀ φ φ₀ q)
    (hw : W = a.a.weight (q*c^2 : ℝ) δ A φ₀) :
    FrameInput (narrow a Ω₂) S Y Z u₀ z₀ φ φ₀ W y₀ d₀ c M σ q δ A := by
  have he := r.inner t
  have y := p.onSubset he (omega_open _ _ _ _)
  exact ⟨r.box.onSubset he,y.model,fun _ hx => r.coords.scalar (he hx) hx,
    fun _ hx => r.coords.radius (he hx) hx,r.radii.onSubset he,r.realR,r.realU,r.realB,
    fun i x hx => r.slope i x (he hx), fun _ hx => r.coords.beta_size (he hx) hx,
    y.axial,y.indep,y.phase.radial,y.phase.energy,y.phase.centre,y.phase.identity,hw⟩

theorem bounded (u : FrameSpray a Γ u₀ d₀ h rank M σ) :
    Bounded s Λ (SprayPoly.cap ι M rank) := by
  have hr : ∀ i, Normal.RealOn Λ (a.a.u i) :=
    fun i x _ => congrArg (fun f : Coef (Phase V) => f.val x) (r.realU i)
  have hb : ∀ i, Normal.RealOn Λ (a.a.β i) :=
    fun i x _ => congrArg (fun f : Coef (Phase V) => f.val x) (r.realB i)
  have hu := (CoordJets.slope_size a (r.box.smallCell r.ss r.slope t.shift t.disp) hr hb).1
  -- The unweighted spray is independent of A. Use its uniform value
  -- bound at parameter 1 here, retaining the physical A on Ω₂.
  have hi : ∀ i, sizeOn Λ (a.a.β i) (2*1) := by rw [mul_one]; exact r.imag
  have d : SprayPoly.Data s β Λ Γ a.a.u a.a.β u₀ d₀ M σ h 1 :=
    ⟨r.box.hm,r.box.sig,r.box.sig',t.hh,t.hh',zero_le_one,r.box.hm,r.box.u₀',r.box.d₀',
      r.realU,r.realB,CoordJets.u_full a hu,CoordJets.beta_full a r.box.hm r.box.hm hi,
      CoordJets.beta_tang a zero_le_one hi,u.real,u.all,u.small⟩
  exact d.bounded rank (funext a.slope) u.qeq u.geq u.ceq (radius_two r.rr le_rfl)

theorem package (u : FrameSpray a Γ u₀ d₀ h rank M σ)
    (p : PhaseResult a S Y Z u₀ z₀ y₀ d₀ φ φ₀ q)
    (hw : W = a.a.weight (q*c^2 : ℝ) δ A φ₀) :
    Ω₂ ⊆ Λ ∧
    PhaseBounds c q δ A (graphShift ι (upperCost ι M)) s W (central a S Y Z u₀ z₀ y₀ d₀) ∧
    WeightBounds s Λ W A (upperCost ι M) ∧ Bounded s Λ (SprayPoly.cap ι M rank) ∧
    FrameInput (narrow a Ω₂) S Y Z u₀ z₀ φ φ₀ W y₀ d₀ c M σ q δ A ∧
    FrameSpray (narrow a Ω₂) Γ u₀ d₀ h rank M σ := by
  have w := p.upper r.box (fun x hx => (r.ss x hx).trans (by norm_num)) r.radii hw
    t.ha' t.hq t.small t.ha.le
  exact ⟨r.inner t,w.phaseBounds r.coords (r.mass t) t.hd t.hd',w.weightBounds,
    r.bounded t u,r.lower t p hw,u.onSubset (r.inner t)⟩

end WideInput
end
end OnePatch.Physical.Geometry
