import JetLineActual
import CRNormalized

/-! On the seven-box the buffered test and the first base derivatives
satisfy the Cauchy–Riemann equation in every transverse direction. -/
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


theorem jet_line_cr (hU : AffineAnalytic r U) (ht : 0 < T)
    (i : Index V a) (ha : a ≤ 1/100) (hc : c ≤ 1/200)
    (hr : 0 < r) (h : 2*a < (r/4)^2)
    {p : Phase V} (hp : p ∈ omega V c c 8)
    {k : Phase V → ℂ} (hk : DifferentiableAt ℝ k p)
    (he : k =ᶠ[𝓝 p] unbuffered T U i) (u : V) :
    partialD (0,u) k p = Complex.I * partialD (Boxes.slope u) k p := by
  let A : ℂ →L[ℝ] Phase V := Complex.reCLM.smulRight (Boxes.slope u) +
    Complex.imCLM.smulRight (0,u)
  have eq : (fun z => verticalShift u z p) = fun z => p + A z := by
    funext z
    simp [verticalShift,A,Boxes.slope,Boxes.shift]
    exact Prod.ext (Prod.ext (by simp) (Prod.ext (by simp)
      (Prod.ext (by simp) (Prod.ext rfl (by simp))))) rfl
  have ez : verticalShift u 0 p = p := by
    simpa only [map_zero,add_zero] using congrFun eq 0
  have hs : HasFDerivAt (fun z => verticalShift u z p) A 0 := by
    rw [eq]
    exact A.hasFDerivAt.const_add _
  let D := {z | verticalShift u z p ∈ omega V c c 8}
  have hD : IsOpen D := by
    apply (show IsOpen (omega V c c 8) from isOpen_ball.prod isOpen_ball).preimage
    rw [eq]
    exact continuous_const.add A.continuous
  have h₀ : (0:ℂ) ∈ D := by change verticalShift u 0 p ∈ omega V c c 8; rwa [ez]
  let η := ((place a i.val p.1).2.2.2.2 : ℂ)
  obtain ⟨_,g,_,hd⟩ := hU.placed (D := D) ht i ha hc hr h (fun _ : Unit => p)
    u continuous_const (fun _ hz _ => hz) (Reflected.scalar η)
  have dd : HasDerivAt (fun z => k (verticalShift u z p)) (g (0,())) 0 := by
    apply (hd 0 h₀ ()).congr_of_eventuallyEq
    have hh : Tendsto (fun z => verticalShift u z p) (𝓝 0) (𝓝 p) := by
      simpa only [ez] using hs.continuousAt.tendsto
    filter_upwards [hh.eventually he] with z hz
    rw [hz]
    simp [unbuffered,place,verticalShift,Boxes.shift,η]
  have hk' : DifferentiableAt ℝ k (verticalShift u 0 p) := ez.symm ▸ hk
  have ee := (hk'.hasFDerivAt.comp (0:ℂ) hs).unique
    (dd.hasFDerivAt.restrictScalars ℝ)
  have e₁ := DFunLike.congr_fun ee 1
  have e₂ := DFunLike.congr_fun ee Complex.I
  have ea : A 1 = Boxes.slope u := by simp [A]
  have eb : A Complex.I = (0,u) := by simp [A]
  simp only [ContinuousLinearMap.comp_apply,ea,eb,ez] at e₁ e₂
  rw [partialD,partialD,e₁,e₂]
  change Complex.I * g (0,()) = Complex.I * (1 * g (0,()))
  rw [one_mul]

variable {ι : Type*} [MeasurableSpace V] {μ : Measure (Phase V)}
    {Λ : Set (Phase V)} {s : Form (Phase V) ι} {β : ι → Phase V}
    {χ : Coef (Phase V)} {k : Test μ Λ} {E : ι → V}

theorem buffered_holOn (hU : AffineAnalytic r U) (ht : 0 < T)
    (i : Index V a) (ha : a ≤ 1/100) (hc : 0 < c) (hc' : c ≤ 1/200)
    (hr : 0 < r) (h : 2*a < (r/4)^2)
    (he : ∀ p ∈ closedOmega V c c 7, k.val =ᶠ[𝓝 p] unbuffered T U i)
    (hu : ∀ j, s.U j = Boxes.slope (E j)) (hb : ∀ j, β j = (0,E j))
    (hs : Function.support χ.val ⊆ omega V c c 7) : holOn s β χ k := by
  intro j p hp
  have h₇ := hs hp
  have h₈ : p ∈ omega V c c 8 :=
    prod_mono (ball_subset_ball (by linarith : 7*c ≤ 8*c))
      (ball_subset_ball (by linarith : 7*c ≤ 8*c)) h₇
  have hcl : p ∈ closedOmega V c c 7 := prod_mono ball_subset_closedBall ball_subset_closedBall h₇
  have hcr := jet_line_cr hU ht i ha hc' hr h h₈
    ((Concrete.regular k).differentiable (by simp) p) (he p hcl) (E j)
  change (1/2:ℂ) * partialD (s.U j) k.val p + (Complex.I/2) * partialD (β j) k.val p = 0
  rw [hu,hb,hcr,← mul_assoc,div_mul_eq_mul_div Complex.I 2 Complex.I,Complex.I_mul_I]
  ring

end
end OnePatch.Physical.Geometry.Contour
