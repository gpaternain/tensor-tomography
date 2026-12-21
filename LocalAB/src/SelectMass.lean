import Packing
import CoreBoxes
import WideCandidate
import RealWeight

namespace OnePatch.Physical.Geometry
open Set MeasureTheory Metric Boxes Recenter
noncomputable section
set_option maxHeartbeats 1600000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i p x : Coord V} {a c : ℝ}

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure (Coord V)} {δ C T B d A : ℝ}
    {s : Signals V} {ι : Type*} [Fintype ι]

abbrev Family (μ : Measure (Coord V)) (s : Signals V) (a c δ C T : ℝ) :=
  CoreData μ a c C T (fun i => s.energy a δ i.val) (fun i => centralReal a i.val)

def massFn (s : Signals V) (δ : ℝ) (j : ℕ) (i : Index V a) :=
  s.density a δ ((2:ℝ)⁻¹ ^ j) i.val

structure Input (μ : Measure (Coord V)) (s : Signals V) (c δ d B A : ℝ)
    (j : ℕ) (i : Index V a) (F : Phase V → CoreNorm.Data ι) : Prop where
  hol : BoxMass.regular F c
  cont : ContinuousOn F (closedOmega V c (δ*A) 3)
  int : IntegrableOn (fun x => ‖F (x,0)‖^2) (Q V (6*c)) μ
  identify : ∀ x ∈ Q V (6*c), ‖F (x,0)‖^2 = massFn s δ j i x
  cap : ∃ D : ℝ, D^2 * μ.real (closedQ V (3*c)) ≤ (B*Real.exp (d/((R i)⁻¹)))^2 ∧
    ∀ u : V, ‖u‖ ≤ 1 → ∀ z ∈ closedBall (0:ℂ) c,
      ∀ x ∈ closedQ V (3*c), ‖BoxMass.line F u z x‖ ≤ D

variable (b : Family μ s a c δ C T) (j : ℕ) (i : Index V a)

theorem score_integral :
    IntegrableOn (massFn s δ j i) (Q V (c/100)) μ ∧
    Bridge.score b.boxes j i ^ 2 = ∫ x in Q V (c/100), massFn s δ j i x ∂μ := by
  have he : massFn s δ j i = fun x =>
      Real.exp (-2*L j i*centralReal a i.val x) * s.energy a δ i.val x :=
    funext (s.factor δ _ i.property)
  rw [he,b.score_sq]
  exact ⟨b.score_integrable j i,rfl⟩

theorem mass_floor (hc : 1 ≤ C) : 1 ≤ Bridge.M b.boxes j :=
  hc.trans (le_max_left _ _)

theorem mass_cap :
    (∫ x in Q V (c/100), massFn s δ j i x ∂μ) ≤ Bridge.M b.boxes j ^ 2 := by
  rw [← (score_integral b j i).2]
  have h : Bridge.score b.boxes j i ≤ Bridge.M b.boxes j :=
    (le_ciSup (f := Bridge.score b.boxes j) (b.boxes.uniform j) i).trans (le_max_right _ _)
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

theorem make_family (ha : a ≤ 1/100) (hc : c ≤ 1/20000000) (hf : 1 ≤ C)
    (hint : ∀ i : Index V a, IntegrableOn (s.energy a δ i.val) (Q V (c/100)) μ)
    (hexp : ∀ i : Index V a,
      Real.sqrt (∫ x in Q V (c/100), s.energy a δ i.val x ∂μ) ≤ C * Real.exp (2*T*R i)) :
    Family μ s a c δ C T :=
  ⟨ha,zero_lt_one.trans_le hf,fun _ _ _ => s.energy_nonneg _,
    fun i _ hx => realWeight_bounds ha hc i.property hx,hint,
    fun i => (realWeight_meas a i.val).aestronglyMeasurable,hexp⟩

variable [μ.IsAddHaarMeasure]

theorem select_mass (hc : 0 < c) (hc' : c ≤ 1/100) (hf : 1 ≤ C)
    (hB : 0 < B) (pack : Packing V B) (hr : 10 ≤ R i)
    (high : Bridge.M b.boxes j / 2 < Bridge.score b.boxes j i)
    {F : Phase V → CoreNorm.Data ι} (w : Input μ s c δ d B A j i F) :
    Concrete.Selection μ c δ d B A (R i)⁻¹ (Bridge.M b.boxes j) F := by
  have hm := mass_floor b j hf
  have he : (fun x => ‖F (x,0)‖^2) =ᵐ[μ.restrict (Q V (6*c))] massFn s δ j i :=
    (ae_restrict_iff' measurableSet_ball).mpr (Filter.Eventually.of_forall w.identify)
  have hs : Q V (c/100) ⊆ Q V (6*c) := ball_subset_ball (by linarith only [hc])
  have hi : IntegrableOn (massFn s δ j i) (Q V (6*c)) μ := w.int.congr he
  refine ⟨w.hol,w.cont,w.int,?_,?_,?_⟩
  · rw [integral_congr_ae he]
    exact pack μ s b.ha hc hc' i.property hr hi
      (fun z hz => ⟨(score_integral b j ⟨z,hz⟩).1,mass_cap b j ⟨z,hz⟩⟩)
  · have hl : 0 ≤ Bridge.M b.boxes j / 2 := by linarith only [hm]
    exact (pow_le_pow_left₀ hl high.le 2).trans_eq ((score_integral b j i).2.trans
      (integral_congr_ae ((ae_restrict_iff' measurableSet_ball).mpr
        (Filter.Eventually.of_forall (fun x hx => (w.identify x (hs hx)).symm)))))
  · obtain ⟨D,hD,hw⟩ := w.cap
    exact ⟨D,hD.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB.le hm) (Real.exp_pos _).le) 2),hw⟩

end
end OnePatch.Physical.Geometry

