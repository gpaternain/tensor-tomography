import Assembly
import AdjointTail

/-! Build the entire exact operator decomposition from the concrete spray,
the real phase, the coordinate chart and scalar coefficient prices. -/
namespace OnePatch.Physical.Normal
open Concrete MeasureTheory Curvature Complex Perturbation
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [BorelSpace X] [FiniteDimensional ℝ X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {Ω : Set X} {s : Form X ι} {h A : ℝ} {β : ι → X}
  [Fintype ι] [DecidableEq ι] (a : Chart μ Ω s β) (φ W : Coef X) {K₀ L₀ : ℝ}

structure Prices (μ : Measure X) [μ.IsAddHaarMeasure] (Ω : Set X)
    (s : Form X ι) (h A : ℝ) (W : Coef X) where
  b : ℝ
  d : Unit ⊕ Bool → ℝ
  c : DualTail (μ := μ) (Ω := Ω) s h A W → ℝ
  e : DualTail (μ := μ) (Ω := Ω) s h A W → ℝ
  m : Bool × Bool → ℝ
  r : DualTail (μ := μ) (Ω := Ω) s h A W → ℝ
  y : Index ι → ℝ

variable (hr : Reality a.frame W) (hK : 0 ≤ K₀) (hL : 0 ≤ L₀)
    (p : Prices μ Ω s h A W)

def expansion (hr : Reality a.frame W) (hK : 0 ≤ K₀) (hL : 0 ≤ L₀)
    (p : Prices μ Ω s h A W) :
    Expansion a φ W h A (Unit ⊕ ι) (Bool ⊕ ι)
      (Unit ⊕ DualTail (μ := μ) (Ω := Ω) s h A W)
      ((Unit ⊕ Bool) ⊕ DualTail (μ := μ) (Ω := Ω) s h A W)
      ((Bool × Bool) ⊕ DualTail (μ := μ) (Ω := Ω) s h A W)
      (Index ι) := by
  have he : Matches s a.frame := ⟨rfl,rfl,rfl,fun _ => rfl,a.slope⟩
  exact {
    u := AxialBlock.u s a.frame h hK
    v := AxialBlock.v s a.frame h A φ hL
    f := f s a.frame h A W p.b p.c
    g := g s a.frame h A φ W p.d p.e
    z := z s a.frame h A W p.m p.r
    y := fun i => entry s A W μ Ω h i (p.y i)
    modelU := AxialBlock.modelU s a.frame h hK he.S he.T he.Y he.Z
    modelV := AxialBlock.modelV s a.frame h A φ hL he.S he.T he.Y he.Z
    identify := physical_split s a.frame h A φ W he p.b p.d p.c p.e
    normalP := normal_order s A W μ Ω h p.y
    normalPs := normalPs s a.frame h A φ W a.a (fun j => rowDir μ Ω h (s.Z j))
      he p.b p.d p.c p.e p.m p.r (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    symU := symmetricU s a.frame h A W he hr p.b p.c
    symV := symmetricV s a.frame h A φ W he hr p.d p.e
  }

theorem expansion_U (hk : 1 ≤ K₀) (hc : ∀ i, AxialBlock.Coeff s Ω (a.a.u i) K₀) :
    ∀ i, ModelMon s ((expansion a φ W hr hK hL p).u i) :=
  AxialBlock.modelMonU s a.frame h hK rfl rfl hk hc

theorem expansion_V (ht : AxialBlock.Coeff s Ω ((A:ℂ) • dc s.T φ) L₀)
    (hs : AxialBlock.Coeff s Ω (-((A:ℂ) • dc s.S φ)) L₀)
    (hc : ∀ i, AxialBlock.Coeff s Ω (a.a.β i) L₀) :
    ∀ i, ModelMon s ((expansion a φ W hr hK hL p).v i) :=
  AxialBlock.modelMonV s a.frame h A φ hL rfl rfl ht hs hc

end
end OnePatch.Physical.Normal
