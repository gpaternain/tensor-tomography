import KCellTests
import KContinue
import RChartReal

/-! Derive the cell estimates from the scaled equation at real slopes. -/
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

theorem Extension.degree_cell_construction (ℓ : ℕ) (g : Extension T ρ r F P J W')
    (ι : Type*) [Fintype ι] [DecidableEq ι] (M : ℝ) (hc : 0 < c) (hc' : c ≤ 1/200) :
    ∃ (U : CSite V → ℝ →ᵇ ℂ) (K C₁ : ℝ), 0 ≤ K ∧ 0 ≤ C₁ ∧
      ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧
      (∀ x ∈ ball 0 (r/2), ∀ θ, U x θ = degreeContinued ℓ J W' (x,Laurent.Circle.point (T/2) θ)) ∧
      ∀ (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]
        {a₀ q δ rank σ₀ : ℝ} {E : ι → V},
        a₀ ≤ 1/100 → 2*a₀ < (r/4)^2 → 0 < δ → δ ≤ 1 → δ*(8*T) ≤ c →
        (∀ l, ‖E l‖ ≤ 1) → PhysicalBoxes μ ν E U a₀ c q δ T rank M σ₀ →
        Cells μ ν E (degreeUncut ℓ g.positive P) a₀ c q δ (514*T) K C₁ K K T rank M σ₀ := by
  obtain ⟨K,hK,cut⟩ := cutoff_package V ι hc
  obtain ⟨U,C₁,hC,hu,hs,he,test⟩ := g.degree_cell_line_tests ℓ ι M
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
  have tup := degree_cell_tuple_data g hu he hb hB hD ha hc hc' hsmall hL hδ.le hδ' hk wide hΛ hp hY hZ hE
  refine ⟨χ,P₀,P₁,hχ,hχ',hP,hP',tup,f₁,f₂,prof,?_,hP₁,hP₁',f₃,f₄,f₅,f₆,
    hol χ (hx.trans h7),fullprof,hK,crprof⟩
  intro x hxx
  have hg : x ∈ closedOmega V c c 7 :=
    prod_mono ball_subset_closedBall ball_subset_closedBall (h7 (hx hxx))
  exact (cellOperator_eq (k := k) (s := s) (h := h) (hk x hg)).trans (op x (hx hxx))

end

open Set MeasureTheory Boxes Filter CoreNorm Concrete Recenter Metric Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000


variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure (Coord V)} [μ.IsAddHaarMeasure] {ν : Measure V} [ν.IsAddHaarMeasure]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedSpace ℝ H]
    [IsScalarTower ℝ ℂ H] {T c M ρ r : ℝ} {F : Space V → ℝ × V → ℂ}
    {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {J : (ℝ × V) →L[ℝ] H} {W' : Space V × H → ℂ}

theorem Extension.degree_cell_problem (ℓ : ℕ) (g : Extension T ρ r F P J W')
    (n : ℕ) (c M : ℝ) (hc : 0 < c) (hc' : c ≤ 1/20000000) (hM : 1 ≤ M) (hMT : 8*T ≤ M)
    (build : ∀ U : CSite V → ℝ →ᵇ ℂ, ContDiff ℝ ∞ U → HasCompactSupport U →
      (∀ x ∈ ball 0 (r/2), ∀ θ, U x θ = degreeContinued ℓ J W' (x,Laurent.Circle.point (T/2) θ)) →
      ∀ B D q σ₀ : ℝ, 0 < B → 1 ≤ D → 0 < q → q ≤ 1/100 → 0 < σ₀ →
      let δ := q*c^2/D
      Parameters c q (8*T) δ (514*T) B (graphShift (Fin n) (upperCost (Fin n) M)) →
      ∃ (a : ℝ) (E : Fin n → V),
        0 < a ∧ a ≤ 1/100 ∧ 2*a < (r/4)^2 ∧ (∀ l, ‖E l‖ ≤ 1) ∧
        PhysicalBoxes μ ν E U a c q δ T ((ℓ+1 : ℕ) : ℝ) M σ₀) :
    DegreeCellProblem ℓ μ ν g.positive r P := by
  obtain ⟨U,K,C₁,_,_,hu,hs,he,h⟩ := g.degree_cell_construction ℓ (Fin n) M hc (by linarith)
  refine ⟨n,c,514*T,M,K,hc,hc',by linarith [g.positive],hM,hMT,?_⟩
  intro B D q σ₀ hB hD hq hq' hσ δ par
  obtain ⟨a,E,ha,ha',hsm,hE,boxes⟩ := build U hu hs he B D q σ₀ hB hD hq hq' hσ par
  have hδ : δ ≤ 1 := by
    unfold δ
    rw [div_le_iff₀ (by linarith : 0 < D),one_mul]
    exact (mul_le_one₀ par.qmax (sq_nonneg c) (pow_le_one₀ hc.le par.cmax)).trans hD
  have hw : δ*(8*T) ≤ c := by linarith only [par.width,mul_pos par.delta par.apos]
  exact ⟨a,K,C₁,K,E,ha,ha',hsm,h μ ν ha' hsm par.delta hδ hw hE boxes⟩

end

namespace BoxFrame
open Boxes Concrete Set Metric MeasureTheory Filter
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} {c T m ρ r : ℝ}
    {E : Fin n → V} {e : V →ₗ[ℝ] (Fin n → ℝ)} {A : Acceleration V}
    {hA : ContDiff ℝ ∞ A}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedSpace ℝ H]
    [IsScalarTower ℝ ℂ H] {F : Space V → ℝ × V → ℂ}
    {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {J : (ℝ × V) →L[ℝ] H} {W : Space V × H → ℂ}

/-- A purely local statement. The continuation is only prescribed at
the original circle over some neighbourhood of zero. -/
def DegreeLocalEquation (ℓ : ℕ) (E : Fin n → V) (e : V →ₗ[ℝ] (Fin n → ℝ)) (hA : ContDiff ℝ ∞ A)
    (J : (ℝ × V) →L[ℝ] H) (W : Space V × H → ℂ) (T m c : ℝ) : Prop :=
  ∀ U₀ : CSite V → ℝ →ᵇ ℂ, ContDiff ℝ ∞ U₀ → HasCompactSupport U₀ →
    (∀ᶠ x in nhds 0, ∀ θ, U₀ x θ = degreeContinued ℓ J W (x,Laurent.Circle.point (T/2) θ)) →
    ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), equation E e hA U₀ T m a c

variable [MeasurableSpace V] [BorelSpace V]
    (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]

theorem degree_problem (ℓ : ℕ) (o : Ortho E e) (hz : ∀ u v, (A 0 u v).2 = 0)
    (g : Extension T ρ r F P J W)
    (hc : 0 < c) (hc' : c ≤ 1/20000000) (heq : DegreeLocalEquation ℓ E e hA J W T ((ℓ+1 : ℕ) : ℝ) c) :
    DegreeCellProblem ℓ μ ν g.positive r P := by
  obtain ⟨M₀,h⟩ := control E e hA hz
  let M := max M₀ (8*T)
  have b := h M (le_max_left _ _)
  have hM : 8*T ≤ M := le_max_right _ _
  apply g.degree_cell_problem ℓ n c M hc hc' (by linarith only [b.big]) hM
  intro U₀ hu hs he B₀ D q σ₀ _ hD _ hq hσ₀ δ p
  have ho := heq U₀ hu hs ((eventually_mem_set.mpr (ball_mem_nhds _
    (half_pos g.patch))).mono fun x hx => he x hx)
  have hd : δ ≤ 1 := delta_small hc p.cmax hq hD
  obtain ⟨a,ha,ha',hsm,boxes⟩ := (b.boxes_small μ ν o (by linarith only [hc']) hM
    p hd hq hσ₀ g.patch ho).exists
  exact ⟨a,E,ha,ha',hsm,o.unit,boxes⟩

end

open Boxes Concrete Set Metric MeasureTheory Filter Topology Recenter
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} {c T m ρ r : ℝ}
    {E : Fin n → V} {e : V →ₗ[ℝ] (Fin n → ℝ)} {A : Acceleration V}
    {hA : ContDiff ℝ ∞ A}
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedSpace ℝ H]
    [IsScalarTower ℝ ℂ H] {F : Space V → ℝ × V → ℂ}
    {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {J : (ℝ × V) →L[ℝ] H} {W : Space V × H → ℂ}

def DegreeRealEquation (ℓ : ℕ) (E : Fin n → V) (e : V →ₗ[ℝ] (Fin n → ℝ)) (hA : ContDiff ℝ ∞ A)
    (J : (ℝ × V) →L[ℝ] H) (W : Space V × H → ℂ) (T m c : ℝ) : Prop :=
  ∀ U₀ : CSite V → ℝ →ᵇ ℂ, ContDiff ℝ ∞ U₀ → HasCompactSupport U₀ →
    (∀ᶠ x in nhds 0, ∀ θ, U₀ x θ = degreeContinued ℓ J W (x,Laurent.Circle.point (T/2) θ)) →
    ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ (i : Recenter.Index V a) (x : Coord V),
      x ∈ Q V (8*c) → cellOperator (cellForm E e (gamma E e hA i) i (Recenter.R i)⁻¹ m)
        (Recenter.R i)⁻¹ (unbuffered T U₀ i) (x,0) = 0

theorem DegreeRealEquation.complex {ℓ : ℕ} (h : DegreeRealEquation ℓ E e hA J W T m c)
    (g : Extension T ρ r F P J W) (hc : c ≤ 1/200) :
    DegreeLocalEquation ℓ E e hA J W T m c := by
  intro U₀ hu hs he
  obtain ⟨b,hb,hb'⟩ := Metric.eventually_nhds_iff.mp he
  let r' := min b r
  have hr : 0 < r' := lt_min hb g.patch
  have hl : r' ≤ r := min_le_right _ _
  have g' : Extension T ρ r' F P J W :=
    ⟨g.positive,g.margin,hr,hl.trans g.small,g.norm,
      fun _ hx => g.series _ (ball_subset_ball hl hx),
      fun _ hx => g.smooth _ (ball_subset_ball hl hx),
      fun _ hx => g.holo _ (ball_subset_ball hl hx),
      fun _ hx => g.agree _ (ball_subset_ball hl hx)⟩
  have he' : ∀ x ∈ ball 0 (r'/2), ∀ θ, U₀ x θ = degreeContinued ℓ J W (x,Laurent.Circle.point (T/2) θ) :=
    fun _ hx => hb' ((mem_ball.mp hx).trans_le ((half_lt_self hr).le.trans (min_le_left _ _)))
  have hU := (g'.degree_affine_analytic hu he').1
  filter_upwards [h U₀ hu hs he,choose_depth hr one_pos] with a ha hsm
  intro i x hx
  have hcr : CR (omega V c c 8) (unbuffered T U₀ i) := by
    have hd := unbuffered_smooth g.positive hu i
    exact ⟨hd,fun p hp u => jet_line_cr hU g.positive i hsm.2.1 hc hr hsm.2.2.1 hp
      (hd.differentiable (by simp) p) Filter.EventuallyEq.rfl u⟩
  exact (cr_operator (E := E) (e := e) hcr (omega_open _ _ _ _) hA i
    (Recenter.R i)⁻¹ m).unique (ha i) hx

end
end BoxFrame
end OnePatch.Physical.Geometry.Contour
