import CollarDirection
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace OnePatch.Concrete
open Set MeasureTheory Metric Boxes Filter Reflected
open scoped ComplexConjugate ContDiff
noncomputable section

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- Data on a single complex translation. Only equality of VALUES is requested
on the real diameter. G allows the frozen Gaussian to be arbitrarily large. -/
def FullInput (ι : Type*) [Fintype ι] (c b q L h C T : ℝ) (u : Phase V → ℂ) (v : Phase V) : Prop :=
  Good v ∧
  ∃ (U : Set ℂ) (l : Line (↥(closedOmega V c b (33/16))) ι)
      (G : closedOmega V c b (33/16) → ℝ) (k : ℂ × ↥(closedOmega V c b (33/16)) → ℂ),
    IsOpen U ∧ closedBall 0 (c/8) ⊆ U ∧ MapsTo (conj : ℂ → ℂ) U U ∧
    (∀ z ∈ U, ‖z‖ ≤ 1/2) ∧ Small l ∧ Continuous G ∧ (∀ x, 0 ≤ G x) ∧ Regular U k ∧
    (∀ y : ℝ, (y:ℂ) ∈ U → ∀ x : closedOmega V c b (33/16),
      (Real.exp (-L * ((W l q (y,x)).re + G x)) : ℂ) * k (y,x) =
      u (x.val + y • v)) ∧
    (∀ z ∈ closedBall (0:ℂ) (c/8), ∀ x : closedOmega V c b (33/16), ‖k (z,x)‖ ≤ C * Real.exp (T/h))

variable [FiniteDimensional ℝ V] {c b : ℝ}

/-- Independent real and imaginary bumps for the product cell. The
resulting function is one on the entire closed smaller cell. -/
theorem cell_multiplier {i j : ℝ} (hc : 0 < c) (hb : 0 < b) (hi : 0 < i) (hij : i < j) :
    ∃ P : Coef (Phase V), Function.support P.val ⊆ omega V c b j ∧
      (∀ x, ‖P.val x‖ ≤ 1 ∧ ‖1 - P.val x‖ ≤ 1) ∧
      ∀ x ∈ closedOmega V c b i, P.val x = 1 := by
  let f : ContDiffBump (centre V) :=
    ⟨i*c,j*c,mul_pos hi hc,mul_lt_mul_of_pos_right hij hc⟩
  let g : ContDiffBump (0 : V) :=
    ⟨i*b,j*b,mul_pos hi hb,mul_lt_mul_of_pos_right hij hb⟩
  let a : Phase V → ℝ := fun x => f x.1 * g x.2
  have ha : ContDiff ℝ ∞ a :=
    (f.contDiff.comp contDiff_fst).mul (g.contDiff.comp contDiff_snd)
  refine ⟨⟨fun x => (a x : ℂ),Complex.ofRealCLM.contDiff.comp ha⟩,?_,?_,?_⟩
  · intro x hx
    change (a x : ℂ) ≠ 0 at hx
    obtain ⟨hf,hg⟩ := mul_ne_zero_iff.mp (Complex.ofReal_ne_zero.mp hx)
    have hf' : x.1 ∈ Function.support f := hf
    have hg' : x.2 ∈ Function.support g := hg
    rw [f.support_eq] at hf'
    rw [g.support_eq] at hg'
    exact ⟨hf',hg'⟩
  · intro x
    have h₀ : 0 ≤ a x := mul_nonneg f.nonneg g.nonneg
    have h₁ : a x ≤ 1 := mul_le_one₀ f.le_one g.nonneg g.le_one
    change ‖(a x : ℂ)‖ ≤ 1 ∧ ‖1 - (a x : ℂ)‖ ≤ 1
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg h₀,Real.norm_of_nonneg (sub_nonneg.mpr h₁)]
    exact ⟨h₁,sub_le_self _ h₀⟩
  · intro x hx
    change ((f x.1 * g x.2 : ℝ) : ℂ) = 1
    rw [f.one_of_mem_closedBall hx.1,g.one_of_mem_closedBall hx.2,one_mul,Complex.ofReal_one]

theorem exists_full_multiplier (hc : 0 < c) (hb : 0 < b) :
    ∃ P : Coef (Phase V), Function.support P.val ⊆ closedOmega V c b (33/16) ∧
      (∀ x ∈ closedOmega V c b (33/16), ‖P.val x‖ ≤ 1) ∧
      ∀ x ∈ closedOmega V c b 2, P.val x = 1 := by
  obtain ⟨P,hp,hp',he⟩ := cell_multiplier (V := V) (i := 2) (j := 33/16)
    hc hb (by norm_num) (by norm_num)
  exact ⟨P, hp.trans (prod_mono ball_subset_closedBall ball_subset_closedBall),
    fun x _ => (hp' x).1, he⟩

variable [MeasurableSpace V] [BorelSpace V]
  {q : ℝ} (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]

omit [BorelSpace V] in
/-- The volume of the full translation cell is bounded independently
of the width, apart from the prescribed scaling of the measure. -/
theorem full_volume [MeasurableAdd (Coord V)] [MeasurableAdd V] {h : ℝ} (hc : 0 ≤ c) (hh : 0 < h) (hb : b ≤ c) :
    (BoxMass.scaled μ ν h).real (closedOmega V c b (33/16)) ≤
      (μ.prod ν).real (closedOmega V c c 3)*(1/h)^Module.finrank ℝ V := by
  letI : (μ.prod ν).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure μ ν
  have hs : closedOmega V c b (33/16) ⊆ closedOmega V c c 3 := by
    intro x hx
    refine ⟨closedBall_subset_closedBall ?_ hx.1,
      closedBall_subset_closedBall ?_ hx.2⟩
    · linarith only [hc]
    · linarith only [hc,hb]
  have hv := measureReal_mono (μ := μ.prod ν) hs (compact_full c c 3).measure_lt_top.ne
  rw [BoxMass.scaled,Measure.real_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),mul_comm,one_div,inv_pow]
  exact mul_le_mul_of_nonneg_right hv (by positivity)

/-- The full cell estimate accepts an arbitrary upper bound B for the
real norm on Ω₃, provided B is at least the exponential floor. -/
theorem on_full_lines (hc : 0 < c) (hq : 0 < q) (hq' : ‖q‖ ≤ 1) (hl : Collars.rate q c ≤ 1)
    (A₀ C T : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {h A δ B : ℝ} (hh : 0 < h), A = h*L → A ≤ A₀ →
    0 < δ*A → δ*A ≤ c → Real.exp (-5*Collars.rate q c*L) ≤ B →
    letI := BoxMass.scaled_haar μ ν hh
    ∀ {Λ : Set (Phase V)} {P : Coef (Phase V)},
      Function.support P.val ⊆ closedOmega V c (δ*A) (33/16) →
      (∀ x ∈ closedOmega V c (δ*A) (33/16), ‖P.val x‖ ≤ 1) →
      ∀ (w : Test (BoxMass.scaled μ ν h) Λ),
        (∫ x in omega V c (δ*A) 3, ‖w.val x‖^2 ∂BoxMass.scaled μ ν h) ≤ B^2 →
        ∀ (v : Phase V), FullInput ι c (δ*A) q L h C T w.val v → ∀ n : ℕ,
          Nonempty (Residual.Window (Lp ℂ 2 ((BoxMass.scaled μ ν h).comap
            (Subtype.val : closedOmega V c (δ*A) (33/16) → Phase V)))
            (mult (BoxMass.scaled μ ν h) Λ P) (coord (BoxMass.scaled μ ν h) Λ v) w n
            h (c/8) (loss ι A₀ T) B) := by
  filter_upwards [uniform_window (ι := ι) (Phase V) (Module.finrank ℝ V) C
    ((μ.prod ν).real (closedOmega V c c 3)) A₀ T] with L hu
  intro h A δ B hh ha hA hb hb' hB
  letI := BoxMass.scaled_haar μ ν hh
  intro Λ P hp hp' w hw v hv n
  obtain ⟨hg,U,l,G,k,hop,hsub,hc₁,hc₂,hs,hG,hn,hk,he,hbig⟩ := hv
  exact hu (u := w) (v := v) (q := q) (lam := Collars.rate q c) l n
    (compact_full c (δ*A) (33/16)) hp hp' hop hsub (by positivity) hc₁ hc₂ hs hq' hG hn hk
    hh (Collars.rate_pos hq hc).le hl hB
    (ha ▸ hA) he (good_full hc hb hg) hw (full_volume μ ν hc.le hh hb') hbig

end
end OnePatch.Concrete
