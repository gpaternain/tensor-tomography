import CollarDirection
import ExtendN

/-! The two mass estimates use exactly the same untranslated tuple and
the same cap. Neither one uses an estimate on the localized residual. -/
namespace OnePatch.Concrete
open Set MeasureTheory Metric Boxes Filter CoreNorm
noncomputable section

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {c q A₀ δ d B J h A L M : ℝ} {Λ Ω : Set (Phase V)}
  (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]

structure Parameters (c q A₀ δ d B J : ℝ) : Prop where
  cpos : 0 < c
  cmax : c ≤ 1
  qpos : 0 < q
  qmax : q ≤ 1
  apos : 0 < A₀
  delta : 0 < δ
  growth : 0 ≤ d
  wide : 0 < B
  shift : 0 ≤ J
  width : 3*δ*A₀ ≤ c
  gap : 3*(6*d/c)*δ + 18*q*δ^2*A₀^2 ≤ Collars.rate q c

theorem choose_width (hc : 0 < c) (hc' : c ≤ 1) (ha : 0 < A₀)
    (hd : 0 ≤ d) (hb : 0 < B) (hj : 0 ≤ J) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ q : ℝ, 0 < q → q ≤ 1 →
      Parameters c q A₀ (q*c^2/K) d B J := by
  obtain ⟨K,hK,h⟩ := Collars.choice (C := 6*d/c) hc hc' ha
  refine ⟨K,hK,fun q hq hq' => ?_⟩
  obtain ⟨hδ,_,_,hw,hg⟩ := h q hq hq'
  exact ⟨hc,hc',hq,hq',ha,hδ,hd,hb,hj,hw.le.trans (by linarith),hg⟩

def raw {ρ : Measure (Phase V)} (u : Test ρ Λ) : Coef (Phase V) := ⟨u.val, regular u⟩

structure Selection (c δ d B A h M : ℝ) (F : Phase V → Data ι) : Prop where
  hol : BoxMass.regular F c
  cont : ContinuousOn F (closedOmega V c (δ*A) 3)
  int : IntegrableOn (fun x => ‖F (x,0)‖^2) (Q V (6*c)) μ
  large : (∫ x in Q V (6*c), ‖F (x,0)‖^2 ∂μ) ≤ (B*M)^2
  small : (M/2)^2 ≤ (∫ x in Q V (c/100), ‖F (x,0)‖^2 ∂μ)
  cap : ∃ R : ℝ, R^2 * μ.real (closedQ V (3*c)) ≤ (B*M*Real.exp (d/h))^2 ∧
    ∀ u : V, ‖u‖ ≤ 1 → ∀ z ∈ closedBall (0:ℂ) c,
      ∀ x ∈ closedQ V (3*c), ‖BoxMass.line F u z x‖ ≤ R

structure PhaseBounds (c q δ A J : ℝ) (s : Form (Phase V) ι) (φ : Coef (Phase V))
    (W₀ : Phase V → ℂ) : Prop where
  formula : ∀ p ∈ omega V c (δ*A) 1 ∪ outer V c (δ*A), φ.val p =
    (((W₀ p).re + q*(energy p.1-‖p.2‖^2) + q*c^2*(‖p.2‖/(δ*A))^2 : ℝ) : ℂ)
  shift : ∀ p ∈ omega V c (δ*A) 1 ∪ outer V c (δ*A), ‖correction δ A s.Y s.Z φ p‖ ≤ J

def smallOn (ρ : Measure (Phase V)) (c b q L M : ℝ) (v : Phase V → ℂ) : Prop :=
  (∫ x in outer V c b, ‖v x‖^2 ∂ρ) ≤ (M*Real.exp (-5*Collars.rate q c*L))^2

set_option maxHeartbeats 1200000 in
theorem masses (p : Parameters c q A₀ δ d B J) :
    ∀ᶠ L : ℝ in atTop, ∀ {h A M : ℝ} (hh : 0 < h), h ≤ c → A = h*L → A ≤ A₀ → 0 < M →
    letI := BoxMass.scaled_haar μ ν hh
    ∀ (Λ : Set (Phase V)) (s : Form (Phase V) ι) {Ω : Set (Phase V)} (_e : Ω ⊆ Λ) (k : Test (BoxMass.scaled μ ν h) Λ)
      (φ χ : Coef (Phase V)) (hχ : tsupport χ.val ⊆ Ω) (W₀ : Phase V → ℂ),
      Selection μ c δ d B A h M (initial δ h L s.Y s.Z (raw k) W₀) →
      PhaseBounds c q δ A J s φ W₀ →
      (∀ x ∈ omega V c (δ*A) 1, χ.val x = 1) →
      let w := localized φ χ hχ L k
      let v := mult (BoxMass.scaled μ ν h) Λ (weight L φ) k
      0 < N δ h s.Y s.Z w ∧ M * Real.exp (-Collars.rate q c * L) ≤ N δ h s.Y s.Z w ∧
        smallOn (BoxMass.scaled μ ν h) c (δ*A) q L M v.val ∧
        smallOn (BoxMass.scaled μ ν h) c (δ*A) q L M (CoreNorm.momentum h s.Y v).val := by
  filter_upwards [CoreNorm.selected (ι := ι) μ ν p.qpos p.cpos p.delta p.growth p.wide J,
    BoxMass.collar_input (H := Data ι) μ ν p.qpos p.cpos p.delta p.growth p.wide.le
      p.width (1+J) (add_nonneg zero_le_one p.shift) p.gap] with L hl hu
  intro h A M hh hs ha hA hm
  letI := BoxMass.scaled_haar μ ν hh
  intro Λ s Ω e k φ χ hχ W₀ a g hinner w v
  obtain ⟨R,hR,hcap⟩ := a.cap
  have he : EqOn (extend (BoxMass.scaled μ ν h) e w).val
      (weight L φ * raw k : Coef (Phase V)).val (omega V c (δ*A) 1) := by
    intro x hx
    change (weight L φ).val x * (χ.val x * k.val x) = (weight L φ).val x * k.val x
    rw [hinner x hx,one_mul]
  have low := hl hh hs ha hm s.Y s.Z (raw k) φ W₀ _ a.hol a.int a.large a.small hR hcap he
    (fun x hx => g.formula x (Or.inl hx)) (fun x hx => g.shift x (Or.inl hx))
  rw [← extended_N e w] at low
  have up := hu hh ha hA hm.le _ a.hol a.cont a.int a.large hR hcap
  refine ⟨low.1,low.2,up v.val ?_,up (CoreNorm.momentum h s.Y v).val ?_⟩
  · intro x hx
    exact (compare_weighted (k := raw k) (v := v) ha (Filter.EventuallyEq.refl _ _)
      (g.formula x (Or.inr hx)) (g.shift x (Or.inr hx))).1
  · intro x hx
    exact (compare_weighted (k := raw k) (v := v) ha (Filter.EventuallyEq.refl _ _)
      (g.formula x (Or.inr hx)) (g.shift x (Or.inr hx))).2.1

end
end OnePatch.Concrete
