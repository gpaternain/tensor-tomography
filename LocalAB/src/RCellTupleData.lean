import RCellCentral
import RCellGrowth

/-! Assembly of all three components of TupleData on the actual fixed
seven-box. The sole growth factor for the rational weight uses 64*L. -/
namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter CoreNorm Concrete Recenter Metric Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] {a₀ c q T δ d B A M σ₀ K C₁ K₁ K₂ rank h L : ℝ}
    {E : ι → V}

variable [MeasurableSpace V] [DecidableEq ι]
  {μ : Measure (Phase V)} {Λ : Set (Phase V)} {s : Form (Phase V) ι}
  {β : ι → Phase V} {a : Chart μ Λ s β}
  {S Y φ φ₀ W : Coef (Phase V)} {Z : ι → Coef (Phase V)}
  {u₀ z₀ : ι → ℝ} {y₀ d₀ σ : ℝ} {e : V →ₗ[ℝ] (ι → ℝ)}
  {p : Phase V}


variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedSpace ℝ H]
    [IsScalarTower ℝ ℂ H] {ρ r : ℝ} {F : Space V → ℝ × V → ℂ}
    {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {J : (ℝ × V) →L[ℝ] H} {W' : Space V × H → ℂ}
    {U : CSite V → ℝ →ᵇ ℂ} {i : Index V a₀} {j : ℕ}

theorem cell_tuple_data (g : Extension T ρ r F P J W')
    (hu : ContDiff ℝ ∞ U)
    (haU : ∀ x ∈ ball 0 (r/2), ∀ θ, U x θ = continued J W' (x,Laurent.Circle.point (T/2) θ))
    (hb : 0 ≤ B) (hB : ∀ x, ‖U x‖ ≤ B)
    (hD : ∀ v : CSite V, ‖v‖ ≤ 1 → ∀ x, ‖jetTrace U v x‖ ≤ B)
    (ha : a₀ ≤ 1/100) (hc : 0 < c) (hc' : c ≤ 1/200) (h : 2*a₀ < (r/4)^2)
    (hL : Recenter.L j i < 8*T*R i) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    {k : Test μ Λ}
    (he : ∀ p ∈ closedOmega V c c 7, k.val =ᶠ[𝓝 p] unbuffered T U i)
    (hw : WideInput a S Y Z u₀ z₀ y₀ d₀ c M σ δ A (e : V → ι → ℝ))
    (hΛ : omega V c c 7 ⊆ Λ)
    (hp : PhaseResult a S Y Z u₀ z₀ y₀ d₀ φ φ₀ q)
    (hY : s.Y = baseAxis 1 (0:V)) (hZ : ∀ l, s.Z l = baseAxis 0 (E l))
    (hE : ∀ l, ‖E l‖ ≤ 1) :
    TupleData c (Real.sqrt (2+Fintype.card ι) * (T/2*B)) (513*T) (R i)
      (initial δ (R i)⁻¹ (Recenter.L j i) s.Y s.Z (raw k) (central a S Y Z u₀ z₀ y₀ d₀)) := by
  rw [hY,funext hZ]
  let W₀ := central a S Y Z u₀ z₀ y₀ d₀
  let L₀ := Recenter.L j i
  let R₀ := R i
  let f := initial δ R₀⁻¹ L₀ (baseAxis 1 (0:V)) (fun l => baseAxis 0 (E l)) (raw k) W₀
  have hs (p : Phase V) (hx : p ∈ omega V c c 7) : ContDiffAt ℝ ∞ f p := by
    have hw' : ContDiffAt ℝ ∞ (fun x => Complex.exp (-(L₀:ℂ)*W₀ x)) p :=
      (contDiffAt_const.mul (central_smooth hp (hΛ hx))).cexp
    have sm : ContDiff ℝ ∞ (fun p : ℂ × Data ι => p.1 • p.2) :=
      (((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] Data ι →L[ℂ] Data ι).contDiff.comp
        contDiff_fst).clm_apply contDiff_snd).restrict_scalars ℝ
    exact sm.contDiffAt.comp p (hw'.prodMk ((jets_smooth (δ := δ) (h := R₀⁻¹)
      (baseAxis 1 0) (fun l => baseAxis 0 (E l)) (raw k)).contDiffAt))
  refine ⟨fun p hx => ((hs p hx).of_le (by simp)).contDiffWithinAt,?_,?_⟩
  · intro x hx u _
    apply (vertical_complex ((hs x hx).differentiableAt (by simp))).mp
    obtain ⟨h₀,hj⟩ := buffered_base_cr g hu haU i ha hc hc' h (Concrete.regular k) he hx u
    have hl : DifferentiableAt ℂ (fun z => Complex.exp (-(L₀:ℂ) * W₀ (verticalShift u z x))) 0 :=
      ((central_vertical hw.coords hp (hΛ hx) u).const_mul _).cexp
    exact hl.smul (jets_vertical (k := raw k) h₀ (hj 1 0) (fun l => hj 0 (E l)))
  intro x hx
  have ht := g.positive
  have hr : 0 < R₀ := lt_of_lt_of_le (by norm_num) (R_ge i)
  have hl : 0 < L₀ := Recenter.L_pos j i
  have hcl : x ∈ closedOmega V c c 7 := prod_mono ball_subset_closedBall ball_subset_closedBall hx
  have hf := cell_jets_bound (k := raw k) ht hc' ha hδ hδ' hE hx hu (he x hcl) hb hB hD
  have he' : ‖Complex.exp (-(L₀:ℂ)*W₀ x)‖ ≤ Real.exp (512*T*R₀) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg hl.le]
    have h₁ := mul_le_mul_of_nonneg_left (central_bound hw hp (hΛ hx)) hl.le
    exact h₁.trans (by unfold L₀ R₀; linarith only [hL])
  rw [initial,norm_smul]
  apply (mul_le_mul he' hf (norm_nonneg _) (Real.exp_pos _).le).trans_eq
  rw [show 513*T*R i = 512*T*R₀ + T*R i by unfold R₀; ring,Real.exp_add]
  ring

end
end OnePatch.Physical.Geometry.Contour
