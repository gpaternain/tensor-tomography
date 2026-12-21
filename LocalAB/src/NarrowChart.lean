import UpperPhase
import FrameSpray
import SprayBounded

/-! One coordinate system and one choice of coefficients on two
test domains. Only the restrictions of the estimates use inclusion. -/
namespace OnePatch.Physical.Geometry
open Concrete MeasureTheory Curvature Model
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Λ Ω D : Set X} {s : Form X ι} {W : Coef X} {M : ℝ} {n : ℕ}

theorem Jet.onSubset (p : Jet Λ D n W M) (he : Ω ⊆ Λ) : Jet Ω D n W M :=
  ⟨p.pos,fun l hl hd x hx => p.bound l hl hd x (he hx)⟩

variable [MeasurableSpace X] {μ : Measure X} [DecidableEq ι]
  {β : ι → X} {a : Chart μ Λ s β}
  {σ q c d₀ y₀ rank h : ℝ} {S Y φ φ₀ : Coef X} {Z : ι → Coef X} {u₀ z₀ : ι → ℝ}

/-- Realization of the same chart on a new test domain. -/
def narrow (a : Chart μ Λ s β) (Ω : Set X) : Chart μ Ω s β where
  a := {
    U := fun i => coord μ Ω (s.U i)
    V := fun i => coord μ Ω (β i)
    u := a.a.u
    β := a.a.β
    uu := fun _ _ => compatible μ Ω _ _
    uv := fun _ _ => compatible μ Ω _ _
    vv := fun _ _ => compatible μ Ω _ _
    du := fun i j => by have he := a.a.du i j; rw [a.U] at he; exact he
    db := fun i j => by have he := a.a.db i j; rw [a.V] at he; exact he
    ub := fun i j => by have he := a.a.ub i j; rw [a.U] at he; exact he
    vu := fun i j => by have he := a.a.vu i j; rw [a.V] at he; exact he
  }
  U := fun _ => rfl
  V := fun _ => rfl
  slope := a.slope
  fu := a.fu
  fb := a.fb

theorem narrow_independent (he : Ω ⊆ Λ) (p : Independent a.a W) :
    Independent (narrow a Ω).a W := by
  intro i
  have h₁ := (p i).1
  have h₂ := (p i).2
  rw [a.U] at h₁
  rw [a.V] at h₂
  exact ⟨fun x hx => h₁ x (he hx),fun x hx => h₂ x (he hx)⟩

theorem PhaseBox.onSubset (p : PhaseBox a.a D S Y Z u₀ z₀ y₀ d₀ n M σ)
    (he : Ω ⊆ Λ) : PhaseBox (narrow a Ω).a D S Y Z u₀ z₀ y₀ d₀ n M σ :=
  ⟨p.hm,p.sig,p.sig',p.s.onSubset he,p.y.onSubset he,fun i => (p.z i).onSubset he,
    fun i => (p.b i).onSubset he,p.u₀',p.z₀',p.y₀',p.d₀'⟩

variable [Fintype ι] {Γ : SprayPoly.Gamma X ι}

theorem FrameSpray.onSubset (p : FrameSpray a Γ u₀ d₀ h rank M σ)
    (he : Ω ⊆ Λ) : FrameSpray (narrow a Ω) Γ u₀ d₀ h rank M σ :=
  ⟨p.real,fun i k l => (p.all i k l).onSubset he,fun i k l => (p.small i k l).onSubset he,
    p.qeq,p.geq,p.ceq⟩

theorem PhaseResult.onSubset (p : PhaseResult a S Y Z u₀ z₀ y₀ d₀ φ φ₀ q)
    (he : Ω ⊆ Λ) (ho : IsOpen Ω) :
    PhaseResult (narrow a Ω) S Y Z u₀ z₀ y₀ d₀ φ φ₀ q := by
  have d := p.phase
  refine ⟨⟨?_,ho,narrow_independent he d.radial,narrow_independent he d.energy,
    narrow_independent he d.centre,?_,fun x hx => d.identity x (he hx)⟩,
    ⟨ho,p.model.sslope,p.model.t,p.model.cross,fun x hx => p.model.identity x (he hx)⟩,
    p.axial,narrow_independent he p.indep⟩
  · exact ⟨fun i => ⟨s.U i,rfl⟩,fun i => ⟨β i,rfl⟩⟩
  · exact ⟨fun i x hx => d.small.slope i x (he hx),fun x hx => d.small.displacement x (he hx),
      d.small.size⟩

end
end OnePatch.Physical.Geometry
