import KCellTrace
import RCellTupleData
import JetLineTests

/-! Jet line bounds, Cauchy-Riemann equations and growth estimates for a degree-ℓ primitive. -/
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


variable [FiniteDimensional ℝ V] [MeasurableSpace V]

/-- The real restriction, the local contour formula, the translated field
and both translated base derivatives hold for one buffered test. -/
theorem Extension.degree_jet_tests (ℓ : ℕ) (g : Extension T ρ r F P L W) :
    ∃ (U : CSite V → ℝ →ᵇ ℂ) (C : ℝ), 0 ≤ C ∧
      ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧
      (∀ x ∈ ball 0 (r/2), ∀ θ, U x θ = degreeContinued ℓ L W (x,point (T/2) θ)) ∧
      ∀ {a c : ℝ}, a ≤ 1/100 → 0 < c → c ≤ 1/200 → 2*a < (r/4)^2 →
        ∀ (i : Index V a) (μ : Measure (Phase V)),
        ∃ k : Test μ (omega V c c 8),
          Restriction k.val T (degreeUncut ℓ g.positive P) i c ∧
          (∀ x ∈ closedOmega V c c 7, k.val =ᶠ[𝓝 x] unbuffered T U i) ∧
          JetLines c T (R i)⁻¹ C k.val ∧
          ∀ y : ℝ, ∀ b : V, |y| ≤ 1 → ‖b‖ ≤ 1 →
            JetLines c T (R i)⁻¹ C (partialD (baseAxis y b) k.val) := by
  obtain ⟨U,hu,hk,he,test⟩ := g.degree_tests ℓ
  obtain ⟨hU,hj⟩ := g.degree_affine_analytic hu he
  obtain ⟨M,hm,hM,hM'⟩ := trace_jet_bound hu hk
  have ht := g.positive
  refine ⟨U,T/2*M,by positivity,hu,hk,he,?_⟩
  intro a c ha hc hc' h i μ
  obtain ⟨k,hr,hk'⟩ := test ha hc hc' h i μ
  refine ⟨k,hr,hk',hU.jetLines ht i ha hc hc' g.patch h hM
    (fun x hx => (hk' x hx).eq_of_nhds),?_⟩
  intro y b hy hb
  have hs := (scaledAxis_norm i ha y b).trans (max_le hy hb)
  apply (hj (scaledAxis i y b)).jetLines ht i ha hc hc' g.patch h (hM' _ hs)
  intro x hx
  exact baseAxis_derivative ht hu i (hk' x hx) y b

end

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

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem Extension.degree_cell_line_tests (ℓ : ℕ) (g : Extension T ρ r F P L W) (ι : Type*) [Fintype ι]
    [DecidableEq ι] (M : ℝ) :
    ∃ (U : CSite V → ℝ →ᵇ ℂ) (C₁ : ℝ), 0 ≤ C₁ ∧
      ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧
      (∀ x ∈ ball 0 (r/2), ∀ θ, U x θ = degreeContinued ℓ L W (x,point (T/2) θ)) ∧
      ∀ {a c : ℝ}, a ≤ 1/100 → 0 < c → c ≤ 1/200 → 2*a < (r/4)^2 →
        ∀ (i : Index V a) (μ : Measure (Phase V)) [μ.IsAddHaarMeasure],
        ∃ k : Test μ (omega V c c 8),
          Restriction k.val T (degreeUncut ℓ g.positive P) i c ∧
          (∀ x ∈ closedOmega V c c 7, k.val =ᶠ[𝓝 x] unbuffered T U i) ∧
          ∀ (s : Form (Phase V) ι) (β : ι → Phase V) (E : ι → V),
            (∀ j, s.U j = Boxes.slope (E j)) → (∀ j, β j = (0,E j)) →
            (∀ χ : Coef (Phase V), Function.support χ.val ⊆ omega V c c 7 → holOn s β χ k) ∧
            (s.T = Boxes.radial V → s.Y = baseAxis 1 (0:V) → (∀ j, s.Z j = baseAxis 0 (E j)) →
            (∀ j, ‖E j‖ ≤ 1) →
            ∀ (b : Chart μ (omega V c c 8) s β) (S Y : Coef (Phase V)) (Z : ι → Coef (Phase V))
              (u₀ z₀ : ι → ℝ) (y₀ d₀ σ q δ L₀ : ℝ) (e : V →ₗ[ℝ] (ι → ℝ)),
              let h := (R i)⁻¹
              let A := h*L₀
              WideInput b S Y Z u₀ z₀ y₀ d₀ c M σ δ A e →
              FrameSize ι c M σ q δ h A → 0 < δ*A → δ*A ≤ c →
              ∀ φstar φ₀ : Coef (Phase V),
              PhaseResult b S Y Z u₀ z₀ y₀ d₀ φstar φ₀ q →
              let φ := b.a.weight (q*c^2 : ℝ) δ A φ₀
              let v := mult μ (omega V c c 8) (weight L₀ φ) k
              family s (LineInput ι c (δ*A) q L₀ h C₁ T v.val) ∧
              LineInput ι c (δ*A) q L₀ h C₁ T (CoreNorm.momentum h s.Y v).val s.T ∧
              FullInput ι c (δ*A) q L₀ h C₁ T v.val s.T ∧
              FullInput ι c (δ*A) q L₀ h C₁ T (CoreNorm.momentum h s.Y v).val s.T ∧
              (∀ j, FullInput ι c (δ*A) q L₀ h C₁ T
                ((δ:ℂ) • CoreNorm.momentum h (s.Z j) v).val s.T) ∧
              ∀ j, ∀ t : ℝ, |t| ≤ 1 → FullInput ι c (δ*A) q L₀ h C₁ T v.val (s.T + t • s.U j)) := by
  obtain ⟨U,C,hC,hu,hs,he,test⟩ := g.degree_jet_tests ℓ
  have hB : 0 ≤ jetMultiplierBound ι M := zero_le_one.trans (le_max_left _ _)
  refine ⟨U,2*jetMultiplierBound ι M*C,by positivity,hu,hs,he,?_⟩
  intro a c ha hc hc' h i μ _
  obtain ⟨k,hr,hk,hf,hd⟩ := test ha hc hc' h i μ
  refine ⟨k,hr,hk,?_⟩
  intro s β E hU hβ
  refine ⟨fun χ hχ => buffered_holOn (g.degree_affine_analytic hu he).1 g.positive i ha hc hc'
    g.patch h hk hU hβ hχ,?_⟩
  intro hT hY hZ hE b S Y Z u₀ z₀ y₀ d₀ σ q δ L₀ e h' A wide t hb hb' φstar φ₀ hp
  have hΛ : omega V c c 7 ⊆ omega V c c 8 :=
    prod_mono (ball_subset_ball (by linarith : 7*c ≤ 8*c))
      (ball_subset_ball (by linarith : 7*c ≤ 8*c))
  have hh : 0 < (R i)⁻¹ := inv_pos.mpr (by linarith [R_ge i])
  exact actual_cell_lines (k := k) (L₀ := L₀) wide hp rfl t hc hc' hb hb' hΛ
    rfl hh g.positive hC hT hU hY hZ hE hf hd

end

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


theorem degree_buffered_base_cr {ℓ : ℕ} (g : Extension T ρ r F P L W)
    (hu : ContDiff ℝ ∞ U)
    (haU : ∀ x ∈ ball 0 (r/2), ∀ θ, U x θ = degreeContinued ℓ L W (x,point (T/2) θ))
    (i : Index V a) (ha : a ≤ 1/100) (hc : 0 < c) (hc' : c ≤ 1/200)
    (h : 2*a < (r/4)^2) {k : Phase V → ℂ} (hk : ContDiff ℝ ∞ k)
    (he : ∀ p ∈ closedOmega V c c 7, k =ᶠ[𝓝 p] unbuffered T U i)
    {p : Phase V} (hp : p ∈ omega V c c 7) (u : V) :
    partialD (0,u) k p = Complex.I * partialD (Boxes.slope u) k p ∧
    ∀ (y : ℝ) (b : V),
      partialD (0,u) (partialD (baseAxis y b) k) p =
        Complex.I * partialD (Boxes.slope u) (partialD (baseAxis y b) k) p := by
  obtain ⟨hU,hJ⟩ := g.degree_affine_analytic hu haU
  have h₈ : p ∈ omega V c c 8 :=
    prod_mono (ball_subset_ball (by linarith : 7*c ≤ 8*c))
      (ball_subset_ball (by linarith : 7*c ≤ 8*c)) hp
  have hi : omega V c c 7 ⊆ closedOmega V c c 7 :=
    prod_mono ball_subset_closedBall ball_subset_closedBall
  refine ⟨jet_line_cr hU g.positive i ha hc' g.patch h h₈
    (hk.differentiable (by simp) p) (he _ (hi hp)) u,?_⟩
  intro y b
  apply jet_line_cr (hJ (scaledAxis i y b)) g.positive i ha hc' g.patch h h₈
    ((partial_smooth hk _).differentiable (by simp) p) _ u
  have ho : IsOpen (omega V c c 7) := isOpen_ball.prod isOpen_ball
  filter_upwards [ho.mem_nhds hp] with x hx
  exact baseAxis_derivative g.positive hu i (he x (hi hx)) y b

end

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

theorem degree_cell_tuple_data {ℓ : ℕ} (g : Extension T ρ r F P J W')
    (hu : ContDiff ℝ ∞ U)
    (haU : ∀ x ∈ ball 0 (r/2), ∀ θ, U x θ = degreeContinued ℓ J W' (x,Laurent.Circle.point (T/2) θ))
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
    obtain ⟨h₀,hj⟩ := degree_buffered_base_cr g hu haU i ha hc hc' h (Concrete.regular k) he hx u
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
