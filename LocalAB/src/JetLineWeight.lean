import JetLineActual
import FullDirections

/-! Separate the phase computation from the contour. The set in
TranslatedInput can be either integration region of the cell. -/
namespace OnePatch.Physical.Geometry.Contour
open Recenter Boxes Topology Laurent Laurent.Circle Concrete Filter Set Metric MeasureTheory Reflected
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V Y X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    [TopologicalSpace X] {D : Set ℂ}
    {T ρ r a c : ℝ} {F : Space V → ℝ × V → ℂ}
    {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {L : (ℝ × V) →L[ℝ] Y} {W : Space V × Y → ℂ}
    {U : CSite V → ℝ →ᵇ ℂ}

open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] {s : Set (Phase V)}
    {b q h C B L₀ τ : ℝ} {u v : V} {φ : Coef (Phase V)}

def TranslatedInput (ι : Type*) [Fintype ι] (s : Set (Phase V))
    (c q L₀ h C T : ℝ) (f : Phase V → ℂ) (v : Phase V) : Prop :=
  Good v ∧
  ∃ (D : Set ℂ) (l : Reflected.Line (↥s) ι)
      (G : s → ℝ) (k : ℂ × ↥s → ℂ),
    IsOpen D ∧ closedBall 0 (c/8) ⊆ D ∧ MapsTo (conj : ℂ → ℂ) D D ∧
    (∀ z ∈ D, ‖z‖ ≤ 1/2) ∧ Reflected.Small l ∧ Continuous G ∧ (∀ x, 0 ≤ G x) ∧ Regular D k ∧
    (∀ y : ℝ, (y:ℂ) ∈ D → ∀ x : s,
      (Real.exp (-L₀ * ((Reflected.W l q (y,x)).re + G x)) : ℂ) * k (y,x) =
      f (x.val + y • v)) ∧
    (∀ z ∈ closedBall (0:ℂ) (c/8), ∀ x : s, ‖k (z,x)‖ ≤ C * Real.exp (T/h))

def PhaseTranslation (ι : Type*) [Fintype ι] (s : Set (Phase V))
    (c q : ℝ) (φ : Coef (Phase V)) (v : Phase V) : Prop :=
  ∃ (l : Reflected.Line (↥s) ι) (G : s → ℝ), Reflected.Small l ∧ Continuous G ∧
    (∀ x, 0 ≤ G x) ∧ ∀ y : ℝ, (y:ℂ) ∈ ball (0:ℂ) (c/4) → ∀ x : s,
      φ.val (x.val + y • v) = (((Reflected.W l q (y,x)).re + G x : ℝ) : ℂ)

def RegularMultiplier (s : Set (Phase V)) (c B : ℝ) (g : Phase V → ℂ) (v : Phase V) : Prop :=
  ∃ H : ℂ × ↥s → ℂ, Regular (ball 0 (c/4)) H ∧
    (∀ y : ℝ, (y:ℂ) ∈ ball (0:ℂ) (c/4) → ∀ x : s, H (y,x) = g (x.val + y • v)) ∧
    ∀ z ∈ closedBall (0:ℂ) (c/8), ∀ x : s, ‖H (z,x)‖ ≤ B

theorem weighted_jet_lines (hc : 0 < c) (hc' : c ≤ 1) (hb : b ≤ c)
    (ht : 0 < T) (hh : 0 < h) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ht' : |τ| ≤ 1) (hu : ‖u‖ ≤ 1) (hs : s ⊆ closedOmega V c b (33/16))
    (hp : PhaseTranslation ι s c q φ (Boxes.shift τ u,0))
    {f f₁ f₂ g₁ g₂ : Phase V → ℂ}
    (hf₁ : JetLines c T h C f₁) (hf₂ : JetLines c T h C f₂)
    (hg₁ : RegularMultiplier s c B g₁ (Boxes.shift τ u,0))
    (hg₂ : RegularMultiplier s c B g₂ (Boxes.shift τ u,0))
    (he : ∀ p, f p = (weight L₀ φ).val p * (g₁ p * f₁ p + g₂ p * f₂ p)) :
    TranslatedInput ι s c q L₀ h (2*B*C) T f (Boxes.shift τ u,0) := by
  obtain ⟨l,G,hl,hG,hn,hφ⟩ := hp
  obtain ⟨K,hK,ek,bk⟩ := hf₁ hb ht' hu s hs
  obtain ⟨J,hJ,ej,bj⟩ := hf₂ hb ht' hu s hs
  obtain ⟨H,hH,eh,bh⟩ := hg₁
  obtain ⟨A,hA,ea,ba⟩ := hg₂
  refine ⟨good_pair ht' hu,ball 0 (c/4),l,G,fun p => H p * K p + A p * J p,
    isOpen_ball,closedBall_subset_ball (by linarith),?_,?_,hl,hG,hn,
    Reflected.add (Reflected.mul hH hK) (Reflected.mul hA hJ),?_,?_⟩
  · intro z hz
    simpa only [mem_ball_zero_iff,Complex.norm_conj] using hz
  · intro z hz
    exact (mem_ball_zero_iff.mp hz).le.trans (by linarith)
  · intro y hy x
    simp only [ek y hy,ej y hy,eh y hy,ea y hy,he,weight,hφ y hy x,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
  intro z hz x
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  have hm : C * Real.exp ((3*T/4)/h) ≤ C * Real.exp (T/h) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by linarith) hh.le)) hC
  exact (add_le_add (mul_le_mul (bh z hz x) ((bk z hz x).trans hm) (norm_nonneg _) hB)
    (mul_le_mul (ba z hz x) ((bj z hz x).trans hm) (norm_nonneg _) hB)).trans_eq (by ring)

theorem regularMultiplier_const {v : Phase V} {d : ℂ} (hd : ‖d‖ ≤ B) :
    RegularMultiplier s c B (fun _ => d) v :=
  ⟨fun _ => d,Reflected.scalar _,fun _ _ _ => rfl,fun _ _ _ => hd⟩

theorem TranslatedInput.full {f : Phase V → ℂ} {v : Phase V}
    (hi : TranslatedInput ι (closedOmega V c b (33/16)) c q L₀ h C T f v) :
    FullInput ι c b q L₀ h C T f v := hi

theorem TranslatedInput.line {f : Phase V → ℂ} {v : Phase V}
    (hi : TranslatedInput ι (collar V c b) c q L₀ h C T f v) :
    LineInput ι c b q L₀ h C T f v := hi

end
end OnePatch.Physical.Geometry.Contour
