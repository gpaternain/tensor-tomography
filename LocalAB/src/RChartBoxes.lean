import RChartChoose
import RCellBoxes

/-! Complete the geometric and scale inputs for PhysicalBoxes. The
remaining pointwise hypothesis concerns the explicit differential
operator on the contour itself. -/
namespace OnePatch.Physical.Geometry.Contour.BoxFrame
open Boxes Concrete Set Metric MeasureTheory Filter
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000

variable {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Fintype ι] [DecidableEq ι] {a c M σ σ₀ q d J B₀ δ T m r : ℝ}
    {E : ι → V} {e : V →ₗ[ℝ] (ι → ℝ)} {A : Acceleration V}
    {hA : ContDiff ℝ ∞ A} {U₀ : CSite V → ℝ →ᵇ ℂ}

open Recenter

def equation (E : ι → V) (e : V →ₗ[ℝ] (ι → ℝ)) (hA : ContDiff ℝ ∞ A)
    (U₀ : CSite V → ℝ →ᵇ ℂ) (T m a c : ℝ) : Prop :=
  ∀ (i : Index V a) (x : Phase V), x ∈ omega V c c 2 →
    cellOperator (cellForm E e (gamma E e hA i) i (Recenter.R i)⁻¹ m)
      (Recenter.R i)⁻¹ (unbuffered T U₀ i) x = 0

variable [MeasurableSpace V] (μ : Measure (Coord V)) (ν : Measure V)

theorem Control.boxes (b : Control E e hA M) (o : Ortho E e)
    (hc : c ≤ 1/200) (hT : 8*T ≤ M) (p : Parameters c q (8*T) δ d B₀ J)
    (hδ : δ ≤ 1) (fit : Fits ι M q σ σ₀) (ha : a ≤ 1/100) (hs : 2*a < σ^2)
    (heq : equation E e hA U₀ T m a c) :
    PhysicalBoxes μ ν E U₀ a c q δ T m M σ₀ := by
  refine ⟨0,?_⟩
  intro j i _ _ hL h A' Λ ρ
  obtain ⟨t,hc'⟩ := fit.frame hc hT p hδ hL
  let Γ := gamma E e hA i
  refine ⟨cellForm E e Γ i h m,imag E,cell o ρ c Γ i h m,scalar S,scalar Y,
    fun k => scalar (Z e k),Γ,σ,e,?_,rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ => rfl,
    fit.cap,t,wide o i p.cpos hc b.big fit.pos fit.one hs hc',
    b.spray o i hc fit.pos fit.one ha hs,?_⟩
  · change Good (start V)
    simp [start,Good,Prod.norm_def]
  · intro x hx
    exact heq i x ⟨hx.1,ball_subset_ball
      (mul_le_mul_of_nonneg_left hc' (by norm_num : (0:ℝ) ≤ 2)) hx.2⟩

theorem Control.boxes_small (b : Control E e hA M) (o : Ortho E e)
    (hc : c ≤ 1/200) (hT : 8*T ≤ M) (p : Parameters c q (8*T) δ d B₀ J)
    (hδ : δ ≤ 1) (hq : q ≤ 1/100) (hσ₀ : 0 < σ₀) (hr : 0 < r)
    (heq : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), equation E e hA U₀ T m a c) :
    ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < a ∧ a ≤ 1/100 ∧ 2*a < (r/4)^2 ∧
      PhysicalBoxes μ ν E U₀ a c q δ T m M σ₀ := by
  obtain ⟨σ,fit⟩ := choose_scale ι M hq hσ₀
  filter_upwards [heq,choose_depth hr fit.pos] with a ha h
  exact ⟨h.1,h.2.1,h.2.2.1,b.boxes μ ν o hc hT p hδ fit h.2.1 h.2.2.2 ha⟩

end
end OnePatch.Physical.Geometry.Contour.BoxFrame
