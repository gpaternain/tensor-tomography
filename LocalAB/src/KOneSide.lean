import KMark
import KPatchRegular
import KSubtract
import KNormal
import KPrepared

/-! Continuation through contact. The tensor used for subtraction is
constructed from fixed samples of the solution on the patch. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open SprayPatchND
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6500

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {c : VelocityChart E V} {u : E × V → ℝ} {p : E × V} {s : E → ℝ}
    {C : ContactChart Z c.ev p s} [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]
    {k : ℕ} {f : E → E [×(k+1)]→L[ℝ] ℝ}


open MeasureTheory Boxes
variable [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure (Coord Z)) [μ.IsAddHaarMeasure] (ν : Measure Z) [ν.IsAddHaarMeasure]
    (m : Measure (Site Z)) [m.IsAddHaarMeasure]

include μ ν m in
theorem FrameTransport.tensor_cross (dim : Module.finrank ℝ E = 2 + Module.finrank ℝ Z)
    (T : FrameTransport c 0)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hΓ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.Γ x)
    (hi : (T.g.σ p.1).IsInvertible)
    (hw : ∀ᶠ z : E × E in 𝓝 (p.1,(c.θ p.2).val),
      ContDiffAt ℝ ∞ (fun z : E × E => ‖z.2‖^k * u (z.1,c.radial z.2)) z)
    (hu : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ u z ∧
      fderiv ℝ u z (T.X z) = f z.1 (fun _ => (c.θ z.2).val))
    {γ₀ : ℝ → E × V} {a : ℝ} (hp : γ₀ a = p)
    (vel : ∀ᶠ t in 𝓝 a, HasDerivAt γ₀ (T.X (γ₀ t)) t)
    (his : ∀ᶠ t in 𝓝 a, t ≠ a → Regular (c.tensorFields k) u (γ₀ t))
    (smooth : ∀ᶠ v in 𝓝 p.2, ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ (fun y => u (y,v)) x)
    {A : Set V} (ho : IsOpen A) (hv : p.2 ∈ A) {b : E → E [×k]→L[ℝ] ℝ}
    (hb : ContDiff ℝ ∞ b)
    (hz : ∀ᶠ x in 𝓝 p.1, s x < 0 → ∀ v ∈ A, (u - c.tensorTrace b) (x,v) = 0)
    (hs : ∀ᶠ y in 𝓝 p.1, ContDiffAt ℝ ∞ s y)
    (hs0 : s p.1 = 0) (hsd : fderiv ℝ s p.1 ≠ 0)
    (ht : fderiv ℝ s p.1 (T.X p).1 = 0) :
    Regular (c.tensorFields k) u p := by
  rw [T.base] at ht
  obtain ⟨C,h,hn⟩ := T.exists_normal p s hσ hi dim hs hs0 hsd ht
  have diff := T.tensor_difference hu (a := b)
    (Eventually.of_forall fun x => hb.differentiable (by simp) x)
  have sm := c.tensor_difference_smooth (p := p) hb hw
  have reg : ∀ᶠ t in 𝓝 a, t ≠ a → Regular (c.tensorFields k) (u - c.tensorTrace b) (γ₀ t) :=
    his.mono fun _ hr ht' => (c.tensor_difference_regular hb).mpr (hr ht')
  have joint := T.tensor_joint_at_mark h hσ hΓ hi sm diff hp vel reg
  obtain ⟨Γ,r,hr,hΓ',h0,eqn⟩ := T.tensor_normal_equation h hn hσ hΓ hi sm diff
  obtain ⟨D,e,o⟩ := BoxFrame.standard Z
  obtain ⟨T₀,ρ,r₀,P,n₀,L,W,g⟩ := joint.extension
  exact h.regular_of_prepared k m smooth b ho hv hz
    (eqn.prepared μ ν o hr hΓ' h0 g)

include μ ν m in
theorem FrameTransport.tensor_contact (dim : Module.finrank ℝ E = 2 + Module.finrank ℝ Z)
    (T : FrameTransport c 0)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hΓ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.Γ x)
    (hi : (T.g.σ p.1).IsInvertible)
    (hw : ∀ᶠ z : E × E in 𝓝 (p.1,(c.θ p.2).val),
      ContDiffAt ℝ ∞ (fun z : E × E => ‖z.2‖^k * u (z.1,c.radial z.2)) z)
    (hu : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ u z ∧
      fderiv ℝ u z (T.X z) = f z.1 (fun _ => (c.θ z.2).val))
    {γ₀ : ℝ → E × V} {a : ℝ} (hp : γ₀ a = p)
    (vel : ∀ᶠ t in 𝓝 a, HasDerivAt γ₀ (T.X (γ₀ t)) t)
    (his : ∀ᶠ t in 𝓝 a, t ≠ a → Regular (c.tensorFields k) u (γ₀ t))
    {A : Set V} (ha : IsPreconnected A) (ho : IsOpen A) (hv : p.2 ∈ A)
    (smooth : ∀ v ∈ A, ∀ᶠ y in 𝓝 p.1, ContDiffAt ℝ ∞ (fun x => u (x,v)) y)
    (ang : ∀ᶠ x in 𝓝 p.1, AnalyticOnNhd ℝ (fun v => u (x,v)) A)
    (side : ∀ᶠ x in 𝓝 p.1, s x < 0 → ∃ v ∈ A, Regular (c.tensorFields k) u (x,v))
    (hs : ∀ᶠ y in 𝓝 p.1, ContDiffAt ℝ ∞ s y)
    (hs0 : s p.1 = 0) (hsd : fderiv ℝ s p.1 ≠ 0)
    (ht : fderiv ℝ s p.1 (T.X p).1 = 0) :
    Regular (c.tensorFields k) u p := by
  obtain ⟨b,hb,hz,_⟩ := c.tensor_fixed_patch ha ho ⟨_,hv⟩ smooth ang side
  exact T.tensor_cross μ ν m dim hσ hΓ hi hw hu hp vel his
    ((ho.eventually_mem hv).mono smooth) ho hv hb hz hs hs0 hsd ht

end
end OnePatch.Physical.Geometry.Contour
