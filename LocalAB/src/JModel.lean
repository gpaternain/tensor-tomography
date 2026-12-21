import JThree
import JExtension

/-! A real local hypothesis giving both the uncorrected and corrected
contour extensions. The spray family must be fixed before choosing the
small scale. Domains, labels and comparison maps may depend on it. -/
namespace OnePatch.Physical.Geometry.Contour
open OnePatch.Midpoint OnePatch.Angular.Calculus.Realization
open Function Filter Topology Metric OnePatch.Boundary OnePatch.RankTwo
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 6800

variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

def SprayModel (F : Space Z → ℝ × Z → ℂ) : Prop :=
  ∃ (ι : Type) (R : LocalSpray Plane ι), ∀ ρ : ℝ, 0 < ρ →
    ∃ (ε : ℝ) (D O : Set ((ℝ × Plane) × Plane))
      (L : (ℝ × Plane) × Plane → Plane × Plane) (s t : ℝ)
      (u : (ℝ × Plane) × Plane → ℂ)
      (A : Space Z →L[ℝ] (ℝ × Plane)) (B : (ℝ × Z) →L[ℝ] (Fin 2 → ℝ))
      (C : (Fin 2 → ℝ) →L[ℝ] (ℝ × Z)) (r b : ℝ),
      0 < ε ∧ ε < ρ ∧ LabelBox R ε D O L s t ∧
      (∃ d : ℝ, d < 1/4 ∧ ∀ z ∈ D, |z.1.1| ≤ d) ∧
      (∀ y q, R.χ y q ∈ Set.Icc (0:ℝ) 1) ∧ (∀ z ∈ D, R.χ z.1 z.2 = 1) ∧
      ContDiffOn ℝ ∞ u D ∧
      (∀ z ∈ D, QuadraticSlope (driftSource (fun _ _ => 1) (R.g ε) (R.lower ε)
        (curry u)) z.1 z.2) ∧
      (∀ z ∈ O, QuadraticSlope (curry u) z.1 z.2) ∧
      (∀ y, C (B y) = y) ∧ 0 < r ∧ 0 < b ∧
      ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 b,
        u (A x,slopeFrame (EuclideanSpace.basisFun (Fin 2) ℝ) (B y)) = F x y

theorem SprayModel.joint {F : Space Z → ℝ × Z → ℂ} (h : SprayModel F) :
    ∃ (v : (ℝ × Plane) × (Fin 2 → ℝ) → ℂ)
      (A : Space Z →L[ℝ] (ℝ × Plane)) (B : (ℝ × Z) →L[ℝ] (Fin 2 → ℝ))
      (C : (Fin 2 → ℝ) →L[ℝ] (ℝ × Z)) (r b : ℝ),
      Joint v ∧ (∀ y, C (B y) = y) ∧ 0 < r ∧ 0 < b ∧
      ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 b, v (A x,B y) = F x y := by
  obtain ⟨ι,R,h⟩ := h
  obtain ⟨ρ,hρ,small⟩ := joint_three R
  obtain ⟨ε,D,O,L,s,t,u,A,B,C,r,b,he,hε,box,slab,bounds,ones,sm,src,ends,hC,hr,hb,eq⟩ := h ρ hρ
  exact ⟨_,A,B,C,r,b,small ε he hε D O L s t box slab bounds ones u sm src ends,hC,hr,hb,eq⟩

theorem SprayModel.extension {F : Space Z → ℝ × Z → ℂ} (h : SprayModel F) :
    SingleExtension F := by
  obtain ⟨v,A,B,C,r,b,hv,hC,hr,hb,eq⟩ := h.joint
  obtain ⟨v',B',_,hv',_,hB',eq'⟩ := hv.normalize_chart A B C hC eq
  exact SingleExtension.of_joint hv' A B' hB' hr hb eq'

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : VelocityChart E V} {w : E × V → ℝ} {p : E × V} {s : E → ℝ}
    {C : ContactChart Z c.ev p s}
    [FiniteDimensional ℝ E]

theorem FrameTransport.extension_from_model (T : FrameTransport c w)
    (h : ContactChart.Adapted c p s T.g.σ C) (a : E → Form E)
    (ha : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ a x)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hi : (T.g.σ p.1).IsInvertible) (hm : SprayModel (C.difference w 0)) :
    SingleExtension (C.difference w a) := by
  obtain ⟨v,A,B,D,r,b,hv,hD,hr,hb,eq⟩ := hm.joint
  exact T.extension_from_joint h a ha hσ hi hv A B D hD hr hb eq

end
end OnePatch.Physical.Geometry.Contour
