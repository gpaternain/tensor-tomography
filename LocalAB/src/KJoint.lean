import KTube
import PMResult
import NJoint

/-! Local angular analyticity for every finite degree of the source
and end patches. For a fixed spray, the smallness threshold can be
chosen before both the degree and the local solution. -/
namespace OnePatch.Angular.Calculus.Realization
open Filter Function
open scoped Topology
noncomputable section
set_option maxHeartbeats 1400000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {v u : (ℝ × E) × E → ℂ} {y : ℝ × E} {q : E}

theorem localized_polynomial (h : v =ᶠ[𝓝 (y,q)] u)
    (hu : PolynomialSlope m (curry u) y q) : PolynomialSlope m (curry v) y q := by
  have he : Tendsto (fun z : E => (y,z)) (𝓝 q) (𝓝 (y,q)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact hu.congr (h.comp_tendsto he)

theorem localized_polynomial_source {χ : ℝ × E → E → ℝ} {g : ℝ × E → E → E}
    {a : ℝ × E → E → ℝ} (h : v =ᶠ[𝓝 (y,q)] u)
    (hu : PolynomialSlope m (driftSource χ g a (curry u)) y q) :
    PolynomialSlope m (driftSource χ g a (curry v)) y q := by
  have he : Tendsto (fun z : E => (y,z)) (𝓝 q) (𝓝 (y,q)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  apply hu.congr
  filter_upwards [he.eventually h.eventuallyEq_nhds] with z hz
  have ha : v =ᶠ[𝓝 (y,z)] u := hz
  have hb : (fun x => curry v x z) =ᶠ[𝓝 y] (fun x => curry u x z) :=
    ha.comp_tendsto (show Tendsto (fun x : ℝ × E => (x,z)) (𝓝 y) (𝓝 (y,z)) from
      tendsto_id.prodMk_nhds tendsto_const_nhds)
  have hd : curry v y =ᶠ[𝓝 z] curry u y :=
    ha.comp_tendsto (show Tendsto (fun x : E => (y,x)) (𝓝 z) (𝓝 (y,z)) from
      tendsto_const_nhds.prodMk_nhds tendsto_id)
  rw [driftSource,driftSource,hb.fderiv_eq,hd.fderiv_eq,hd.eq_of_nhds]

end
end OnePatch.Angular.Calculus.Realization

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6200
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] {Ψ : ℝ → Type*}
variable {P Q : Family E Ψ} {U : (Family E Ψ)ˣ} {w : Setting Ψ}
open OnePatch.Midpoint Metric
variable {n : ℕ}

variable {ι : Type*}

structure DegreeChart (m : ℕ) (R : LocalSpray E ι) (ε : ℝ) (u : (ℝ × E) × E → ℂ)
    (D O : Set ((ℝ × E) × E)) (a : (ℝ × E) × E → ℝ) : Prop where
  domain : IsOpen D
  ends : IsOpen O
  sub : O ⊆ D
  slab : ∃ s : ℝ, s < 1/4 ∧ ∀ z ∈ D, |z.1.1| ≤ s
  smooth : ContDiffOn ℝ ∞ u D
  source : ∀ z ∈ D, PolynomialSlope m (driftSource (fun _ _ => 1) (R.g ε)
    (R.lower ε) (curry u)) z.1 z.2
  regular : ∀ z ∈ O, PolynomialSlope m (curry u) z.1 z.2
  range : ∀ y q, R.χ y q ∈ Set.Icc (0:ℝ) 1
  one : ∀ z ∈ D, R.χ z.1 z.2 = 1
  bump : ContDiff ℝ ∞ a
  compact : HasCompactSupport a
  support : tsupport a ⊆ D
  values : ∀ z, a z ∈ Set.Icc (0:ℝ) 1
  plateau : ∀ᶠ z in 𝓝 0, a z = 1
  transition : tsupport (R.derivative ε a) ⊆ O

variable {R : LocalSpray E ι} {ε : ℝ} {u : (ℝ × E) × E → ℂ}
    {D O : Set ((ℝ × E) × E)} {a : (ℝ × E) × E → ℝ}
    {m : ℕ} (h : DegreeChart m R ε u D O a)
include h
omit [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem DegreeChart.transition_compact :
    IsCompact (tsupport (R.derivative ε a)) := by
  refine IsCompact.of_isClosed_subset h.compact (isClosed_tsupport _) ?_
  refine closure_minimal ?_ (isClosed_tsupport a)
  intro z hz
  by_contra hn
  apply hz
  rw [LocalSpray.derivative, fderiv_of_not_mem_tsupport ℝ hn]
  rfl

omit [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem DegreeChart.product (b : OrthonormalBasis (Fin n) ℝ E) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r, a (y,slopeFrame b x) = 1 := by
  let F : (ℝ × E) × (Fin n → ℝ) → (ℝ × E) × E := fun z => (z.1,slopeFrame b z.2)
  have hf : Continuous F := continuous_fst.prodMk ((slopeFrame_cont b).comp continuous_snd)
  have h0 : F 0 = 0 := by
    change ((0 : ℝ × E),b.repr.symm (0 : EuclideanSpace ℝ (Fin n))) = _
    rw [map_zero]
    rfl
  have ht : Tendsto F (𝓝 0) (𝓝 0) := by simpa only [h0] using hf.tendsto 0
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (ht.eventually h.plateau)
  refine ⟨r,hr,fun x hx y hy => hh (a := (y,x)) ?_⟩
  change (y,x) ∈ ball ((0 : ℝ × E),(0 : Fin n → ℝ)) r
  rw [← ball_prod_same]
  exact ⟨hy,hx⟩

end
end OnePatch.Angular.Calculus.Realization

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6200
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] {Ψ : ℝ → Type*}
variable {P Q : Family E Ψ} {U : (Family E Ψ)ˣ} {w : Setting Ψ}
open OnePatch.Midpoint Metric
variable {n : ℕ} [Measure.IsAddHaarMeasure (volume : Measure (ℝ × E))]

variable {ι : Type*} {R : LocalSpray E ι} {ε : ℝ} {u : (ℝ × E) × E → ℂ}
    {D O : Set ((ℝ × E) × E)} {a : (ℝ × E) × E → ℝ}

/-- In a chart the source condition involves only the original uncut
transport operator. The proof constructs both exponential weights. -/
theorem LocalSpray.chart_polynomial (R : LocalSpray E ι) (b : OrthonormalBasis (Fin n) ℝ E) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε, 0 < ε → ε < ρ →
      ∀ m u D O a, DegreeChart m R ε u D O a → ∃ r : ℝ, 0 < r ∧ HolomorphicSlope b u r := by
  obtain ⟨ρ,hρ,main⟩ := R.holomorphic_polynomial b
  refine ⟨ρ,hρ,?_⟩
  intro ε he hε m u D O a h
  obtain ⟨r,hr,flat⟩ := h.product b
  obtain ⟨s,hs,hsD⟩ := h.slab
  have ha : ∀ z : (ℝ × E) × E, s < |z.1.1| → a z = 0 := by
    intro z hz
    by_contra hn
    exact (not_le_of_gt hz) (hsD z (h.support (subset_tsupport a hn)))
  obtain ⟨hp,hc,hneg⟩ := main_phase h.bump h.compact ⟨s,hs,ha⟩ h.values
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨V,hV,ht,hO,hK⟩ := exists_open_between_and_isCompact_closure
    h.transition_compact h.ends h.transition
  obtain ⟨j,hj,hn,hj0,hjV⟩ := exists_end_phase h.transition_compact hV ht
    ⟨s,hs,fun z hz => hsD z (h.sub (hO (subset_closure hz)))⟩
  let T : TubePhases E := ⟨fun y q => 10 * a (y,q) - 10,j,hp,hj⟩
  obtain ⟨v,hv,hvc,hvt,matchV⟩ := localized_input (IsCompact.union h.compact hK) h.domain
    (Set.union_subset h.support (hO.trans h.sub)) h.smooth h.slab
  have hm : ∀ y q, T.p y q ≠ -10 → (y,q) ∈ tsupport a := by
    intro y q hq
    apply subset_tsupport
    intro hz
    exact hq (by simp [T,hz])
  have hf : ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 r, T.p y (slopeFrame b x) = 0 := by
    intro x hx y hy
    change 10 * a (y,slopeFrame b x) - 10 = 0
    rw [flat x hx y hy,mul_one,sub_self]
  have tube : DegreeTube m b R.χ (R.g ε) (R.lower ε) T v r := by
    refine ⟨hv,hvc,hvt,hr,hf,hc,fun y q => hneg (y,q),hn,h.range,
      fun y q hy => h.one _ (h.support (hm y q hy)),?_,?_,?_⟩
    · intro y q hy
      change driftPhase R.χ (R.g ε) (fun y q => 10 * a (y,q) - 10) y q ≠ 0 at hy
      rw [drift_main h.bump] at hy
      have hi : (y,q) ∈ tsupport a := by
        by_contra hf'
        rw [fderiv_of_not_mem_tsupport ℝ hf'] at hy
        exact hy (by simp)
      have ho : R.χ y q = 1 := h.one _ (h.support hi)
      rw [ho,one_smul] at hy
      have hh : (y,q) ∈ tsupport (R.derivative ε a) :=
        subset_tsupport _ (right_ne_zero_of_mul hy)
      change 10 * a (y,q) - 10 ≤ j y q
      exact (hneg _).trans_eq (hj0 (y,q) hh).symm
    · intro y q hy
      have hi := hm y q hy
      have hd := h.support hi
      apply localized_polynomial_source (matchV (y,q) (Or.inl hi))
      apply (h.source (y,q) hd).congr
      have ht' : Tendsto (fun z : E => (y,z)) (𝓝 q) (𝓝 (y,q)) :=
        tendsto_const_nhds.prodMk_nhds tendsto_id
      filter_upwards [ht'.eventually (h.domain.eventually_mem hd)] with z hz'
      have ho : R.χ y z = 1 := h.one _ hz'
      rw [driftSource,ho]
      rfl
    · intro y q hy
      have hi := subset_closure (hjV y q hy)
      exact localized_polynomial (matchV _ (Or.inr hi)) (h.regular _ (hO hi))
  obtain ⟨F,δ,hδ,hol,agree⟩ := main ε he hε m T v r tube
  refine ⟨r,hr,F,δ,hδ,hol,?_⟩
  filter_upwards [agree,ball_mem_nhds (0 : Fin n → ℝ) hr] with x hx hx'
  refine hx.trans (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ ball 0 r
  · rw [Set.indicator_of_mem hy,Set.indicator_of_mem hy]
    have hi := hm y (slopeFrame b x) (by rw [hf x hx' y hy]; norm_num)
    exact (matchV _ (Or.inl hi)).eq_of_nhds
  · rw [Set.indicator_of_not_mem hy,Set.indicator_of_not_mem hy]

end
end OnePatch.Angular.Calculus.Realization

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets Metric OnePatch.Midpoint
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*}
    {R : LocalSpray E ι} {ε : ℝ} {u : (ℝ × E) × E → ℂ}
    {D O : Set ((ℝ × E) × E)} {L : (ℝ × E) × E → E × E}
    {s t : ℝ}

variable [MeasurableSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  [Measure.IsAddHaarMeasure (volume : Measure (ℝ × E))]
  {n : ℕ}

/-- The small radius is fixed before the chart tube, first integrals,
end regions and solution. The transport equation is uncut on D. -/
theorem LocalSpray.midpoint_polynomial (R : LocalSpray E ι) (b : OrthonormalBasis (Fin n) ℝ E) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ m : ℕ, ∀ ε, 0 < ε → ε < ρ →
      ∀ D O L s t, LabelBox R ε D O L s t →
      (∃ d : ℝ, d < 1/4 ∧ ∀ z ∈ D, |z.1.1| ≤ d) →
      (∀ y q, R.χ y q ∈ Set.Icc (0:ℝ) 1) → (∀ z ∈ D, R.χ z.1 z.2 = 1) →
      ∀ u : (ℝ × E) × E → ℂ, ContDiffOn ℝ ∞ u D →
      (∀ z ∈ D, PolynomialSlope m (driftSource (fun _ _ => 1) (R.g ε) (R.lower ε)
        (curry u)) z.1 z.2) →
      (∀ z ∈ O, PolynomialSlope m (curry u) z.1 z.2) →
      ∃ r : ℝ, 0 < r ∧ HolomorphicSlope b u r := by
  obtain ⟨ρ,hρ,chart⟩ := R.chart_polynomial b
  refine ⟨ρ,hρ,?_⟩
  intro m ε he hε D O L s t h slab range one u smooth source regular
  obtain ⟨a,ha,hc,hd,hv,hp,ht⟩ := h.cutoff
  exact chart ε he hε m u D O a ⟨h.domain,h.ends,h.sub,slab,smooth,source,regular,
    range,one,ha,hc,hd,hv,hp,ht⟩

end
end OnePatch.Angular.Calculus.Realization

namespace OnePatch.Midpoint
open MeasureTheory Filter Function Module Metric Real OnePatch.Physical.Geometry.Contour
open scoped ContDiff Topology
open OnePatch.Angular.Calculus.Realization
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6800

variable {ι : Type*} {n : ℕ}

/-- The same complex ball works at every base derivative order. -/
theorem joint_spray_polynomial (R : LocalSpray (EuclideanSpace ℝ (Fin n)) ι) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ m : ℕ, ∀ ε, 0 < ε → ε < ρ →
      ∀ D O L s t, LabelBox R ε D O L s t →
      (∃ d : ℝ, d < 1/4 ∧ ∀ z ∈ D, |z.1.1| ≤ d) →
      (∀ y q, R.χ y q ∈ Set.Icc (0:ℝ) 1) → (∀ z ∈ D, R.χ z.1 z.2 = 1) →
      ∀ u : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) → ℂ,
      ContDiffOn ℝ ∞ u D →
      (∀ z ∈ D, PolynomialSlope m (driftSource (fun _ _ => 1) (R.g ε) (R.lower ε)
        (curry u)) z.1 z.2) →
      (∀ z ∈ O, PolynomialSlope m (curry u) z.1 z.2) →
      Joint (fun z : (ℝ × EuclideanSpace ℝ (Fin n)) × (Fin n → ℝ) =>
        u (z.1,slopeFrame (EuclideanSpace.basisFun (Fin n) ℝ) z.2)) := by
  let X := EuclideanSpace ℝ (Fin n)
  haveI : Measure.IsAddHaarMeasure ((volume : Measure X).prod (volume : Measure X)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  haveI : Measure.IsAddHaarMeasure (volume : Measure (OnePatch.Angular.Calculus.Realization.Phase X)) := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod
      ((volume : Measure X).prod (volume : Measure X)))
    exact Measure.prod.instIsAddHaarMeasure _ _
  haveI : Measure.IsAddHaarMeasure (volume : Measure (ℝ × X)) := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure X))
    infer_instance
  obtain ⟨ρ,hρ,h⟩ := R.midpoint_polynomial (EuclideanSpace.basisFun (Fin n) ℝ)
  refine ⟨ρ,hρ,?_⟩
  intro m ε he hε D O L s t box slab range ones u smooth source regular
  obtain ⟨r,hr,hg⟩ := h m ε he hε D O L s t box slab range ones u smooth source regular
  apply slope_joint hr hg
  filter_upwards [box.domain.mem_nhds box.center] with z hz
  exact smooth.contDiffAt (box.domain.mem_nhds hz)

end
end OnePatch.Midpoint
