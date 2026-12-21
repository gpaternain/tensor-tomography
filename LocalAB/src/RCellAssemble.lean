import RCellTupleData
import RCellCRProfile
import RCellBoxes

/-! The centre-independent cutoff constant is chosen before the scales.
The same buffered test simultaneously satisfies every clause of Cell. -/
namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter CoreNorm Concrete Recenter Metric Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 170000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] {a₀ c q T δ d B A M σ₀ K C₁ K₁ K₂ rank h L : ℝ}
    {E : ι → V}


variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedSpace ℝ H]
    [IsScalarTower ℝ ℂ H] {ρ r : ℝ} {F : Space V → ℝ × V → ℂ}
    {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {J : (ℝ × V) →L[ℝ] H} {W' : Space V × H → ℂ}

theorem Extension.cell_construction (g : Extension T ρ r F P J W')
    (ι : Type*) [Fintype ι] [DecidableEq ι] (M : ℝ) (hc : 0 < c) (hc' : c ≤ 1/200) :
    ∃ (U : CSite V → ℝ →ᵇ ℂ) (K C₁ : ℝ), 0 ≤ K ∧ 0 ≤ C₁ ∧
      ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧
      (∀ x ∈ ball 0 (r/2), ∀ θ, U x θ = continued J W' (x,Laurent.Circle.point (T/2) θ)) ∧
      ∀ (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]
        {a₀ q δ rank σ₀ : ℝ} {E : ι → V},
        a₀ ≤ 1/100 → 2*a₀ < (r/4)^2 → 0 < δ → δ ≤ 1 → δ*(8*T) ≤ c →
        (∀ l, ‖E l‖ ≤ 1) → PhysicalBoxes μ ν E U a₀ c q δ T rank M σ₀ →
        Cells μ ν E (uncut g.positive P) a₀ c q δ (514*T) K C₁ K K T rank M σ₀ := by
  obtain ⟨K,hK,cut⟩ := cutoff_package V ι hc
  obtain ⟨U,C₁,hC,hu,hs,he,test⟩ := g.cell_line_tests ι M
  obtain ⟨B,hb,hB,hD⟩ := trace_jet_bound hu hs
  refine ⟨U,K,C₁,hK,hC,hu,hs,he,?_⟩
  intro μ _ ν _ a₀ q δ rank σ₀ E ha hsmall hδ hδ' hwidth hE boxes
  obtain ⟨R₀,boxes⟩ := boxes
  refine ⟨Real.sqrt (2+Fintype.card ι) * (T/2*B),513*T,R₀,by linarith [g.positive],?_⟩
  intro j i hr hhsmall hL
  let h := (R i)⁻¹
  let A := h*Recenter.L j i
  let Λ := omega V c c 8
  have hR : 0 < R i := by linarith [R_ge i]
  have hh : 0 < h := inv_pos.mpr hR
  have hA : A ≤ 8*T := by
    unfold A h
    rw [inv_mul_le_iff₀ hR,mul_comm (R i)]
    exact hL.le
  have hA' : 0 < A := mul_pos hh (Recenter.L_pos j i)
  have hw : δ*A ≤ c := (mul_le_mul_of_nonneg_left hA hδ.le).trans hwidth
  have hpos := mul_pos hδ hA'
  letI := BoxMass.scaled_haar μ ν hh
  obtain ⟨s,β,a,S,Y,Z,Γ,σ,e,hS,hT,hU,hY,hZ,hβ,hσ,size,wide,spr,op⟩ := boxes j i hr hhsmall hL
  obtain ⟨k,rest,hk,lines⟩ := test ha hc hc' hsmall i (BoxMass.scaled μ ν h)
  obtain ⟨hol,tests⟩ := lines s β E hU hβ
  have hΛ : omega V c c 7 ⊆ Λ :=
    prod_mono (ball_subset_ball (by linarith : 7*c ≤ 8*c))
      (ball_subset_ball (by linarith : 7*c ≤ 8*c))
  obtain ⟨χ,P₀,P₁,hχ,hχ',hP,hP',prof,hP₁,hP₁',fullprof,crprof⟩ :=
    cut (δ*A) hpos (hw.trans (by linarith)) s β Λ (realAxes_of_frame hS hT hU hY hZ hE hβ)
  have hx : Function.support χ.val ⊆ omega V c (δ*A) 2 := subset_closure.trans hχ
  have h7 : omega V c (δ*A) 2 ⊆ omega V c c 7 :=
    prod_mono (ball_subset_ball (by linarith : 2*c ≤ 7*c))
      (ball_subset_ball (by linarith : 2*(δ*A) ≤ 7*c))
  refine ⟨hh,Λ,s,k,β,a,S,Y,Z,_,_,_,_,σ,Γ,e,hΛ,hY,hZ,rfl,rfl,rfl,rfl,rest,hσ,wide,spr,?_⟩
  intro φstar φ₀ hp φ W₀
  obtain ⟨f₁,f₂,f₃,f₄,f₅,f₆⟩ := tests hT hY hZ hE a S Y Z _ _ _ _ σ q δ
    (Recenter.L j i) e wide size hpos hw φstar φ₀ hp
  have tup := cell_tuple_data g hu he hb hB hD ha hc hc' hsmall hL hδ.le hδ' hk wide hΛ hp hY hZ hE
  refine ⟨χ,P₀,P₁,hχ,hχ',hP,hP',tup,f₁,f₂,prof,?_,hP₁,hP₁',f₃,f₄,f₅,f₆,
    hol χ (hx.trans h7),fullprof,hK,crprof⟩
  intro x hxx
  have hg : x ∈ closedOmega V c c 7 :=
    prod_mono ball_subset_closedBall ball_subset_closedBall (h7 (hx hxx))
  exact (cellOperator_eq (k := k) (s := s) (h := h) (hk x hg)).trans (op x (hx hxx))

end
end OnePatch.Physical.Geometry.Contour
