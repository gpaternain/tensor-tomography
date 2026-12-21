import JDecay
import JTest
import JTruncate

/-! Taking the base Fourier transform of a localized L² germ.
A complex-linear test removes all choices of pointwise representative. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Function Module Metric Real OnePatch.Physical.Geometry.Contour
open scoped ContDiff Topology FourierTransform RealInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6800
variable {p : ℕ} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

structure JointSymbol (u : X × (Fin p → ℝ) → ℂ) (G : X → (Fin p → ℂ) → ℂ)
    (R : ℝ) : Prop where
  pos : 0 < R
  continuous : ∀ z, Continuous (fun ξ => G ξ z)
  holo : ∀ ξ, DifferentiableOn ℂ (G ξ) (ball 0 R)
  rapid : RapidBall G R
  recover : ∀ y ∈ ball 0 R, ∀ x ∈ ball 0 R,
    𝓕⁻ (fun ξ => G ξ (realAngles x)) y = u (y,x)

theorem joint_symbol {V : (Fin p → ℂ) → Lp ℂ 2 (volume : Measure X)} {r R : ℝ}
    {u : X × (Fin p → ℝ) → ℂ} (hr : 0 < r) (hR : 0 < R)
    (hd : DifferentiableOn ℂ V (ball 0 R))
    (hu : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ u z)
    (hv : ∀ᶠ x : Fin p → ℝ in 𝓝 0, ∀ᵐ y ∂volume, y ∈ ball 0 r →
      V (realAngles x) y = u (y,x)) :
    ∃ G d, JointSymbol u G d := by
  obtain ⟨χ,f,d,hχ,hc,hs,df,cf,hδ,one,eq⟩ := real_localization hr hu
  obtain ⟨A,C,hC,bound,probe,cont⟩ := fourier_probe hχ hc
  obtain ⟨r₁,hr₁,he⟩ := Metric.mem_nhds_iff.mp hv
  let M := ‖V 0‖ + 1
  have ht := (hd.continuousOn.continuousAt (ball_mem_nhds 0 hR)).norm
  obtain ⟨r₂,hr₂,hm'⟩ := Metric.mem_nhds_iff.mp (ht.eventually
    (gt_mem_nhds (show ‖V 0‖ < M by unfold M; linarith)))
  let D := min (min R d) (min r₁ r₂)
  have hD : 0 < D := lt_min (lt_min hR hδ) (lt_min hr₁ hr₂)
  have h₁ : D ≤ min R d := min_le_left _ _
  have h₂ : D ≤ min r₁ r₂ := min_le_right _ _
  let G := fun ξ z => A ξ (V z)
  have hol : ∀ ξ, DifferentiableOn ℂ (G ξ) (ball 0 D) :=
    fun ξ => (A ξ).differentiable.comp_differentiableOn
      (hd.mono (ball_subset_ball (h₁.trans (min_le_left _ _))))
  have hb : ∀ ξ, ∀ z ∈ ball 0 D, ‖G ξ z‖ ≤ C*M := by
    intro ξ z hz
    exact (bound ξ _).trans (mul_le_mul_of_nonneg_left (le_of_lt
      (hm' (ball_subset_ball (h₂.trans (min_le_right _ _)) hz))) hC.le)
  have heq : ∀ ξ, ∀ x ∈ ball (0:Fin p → ℝ) D,
      G ξ (realAngles x) = 𝓕 (fun y => f (y,x)) ξ := by
    intro ξ x hx
    have hx' : x ∈ ball 0 d := ball_subset_ball (h₁.trans (min_le_right _ _)) hx
    unfold G
    rw [probe,fourierIntegral_eq',fourierIntegral_eq']
    apply integral_congr_ae
    filter_upwards [he (ball_subset_ball (h₂.trans (min_le_left _ _)) hx)] with y hy
    rw [eq x hx' y]
    by_cases hn : χ y = 0
    · simp [hn]
    rw [hy (hs hn)]
  have h8 : D/8 ≤ D := by linarith
  have h8d : D/8 ≤ d := h8.trans (h₁.trans (min_le_right _ _))
  refine ⟨G,D/8,by positivity,fun z => cont (V z),
    fun ξ => (hol ξ).mono (ball_subset_ball h8),
    transfer_decay hD hol hb df cf heq,?_⟩
  intro y hy x hx
  have hfx : (fun ξ => G ξ (realAngles x)) = 𝓕 (fun y => f (y,x)) :=
    funext fun ξ => heq ξ x (ball_subset_ball h8 hx)
  rw [hfx,slice_inversion f df cf x]
  change f (y,x) = _
  rw [eq x (ball_subset_ball h8d hx) y,
    one y (ball_subset_ball h8d hy),one_mul]

end
end OnePatch.Midpoint
