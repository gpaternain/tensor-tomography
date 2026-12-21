import PMChart
import PMMain
import PMLocal
import PMExtend
import PMTube

/-! Local application with just one real cutoff. -/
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
theorem LocalSpray.chart (R : LocalSpray E ι) (b : OrthonormalBasis (Fin n) ℝ E) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε, 0 < ε → ε < ρ →
      ∀ u D O a, ChartTube R ε u D O a → ∃ r : ℝ, 0 < r ∧ HolomorphicSlope b u r := by
  obtain ⟨ρ,hρ,main⟩ := R.holomorphic b
  refine ⟨ρ,hρ,?_⟩
  intro ε he hε u D O a h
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
  have tube : OnTube b R.χ (R.g ε) (R.lower ε) T v r := by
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
      apply localized_source (matchV (y,q) (Or.inl hi))
      obtain ⟨C,l,B,eq⟩ := h.source (y,q) hd
      refine ⟨C,l,B,?_⟩
      have ht' : Tendsto (fun z : E => (y,z)) (𝓝 q) (𝓝 (y,q)) :=
        tendsto_const_nhds.prodMk_nhds tendsto_id
      filter_upwards [eq,ht'.eventually (h.domain.eventually_mem hd)] with z hz hz'
      have ho : R.χ y z = 1 := h.one _ hz'
      rw [driftSource,ho]
      exact hz
    · intro y q hy
      have hi := subset_closure (hjV y q hy)
      exact localized_quadratic (matchV _ (Or.inr hi)) (h.regular _ (hO hi))
  obtain ⟨F,δ,hδ,hol,agree⟩ := main ε he hε T v r tube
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
