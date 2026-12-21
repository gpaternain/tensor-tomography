import PathOrdered

/-! Input estimates only on the three families of scalar polynomials,
the slope, the radial coordinate and the tangential derivatives of
the total weight. No derivatives of the Gaussian itself are needed. -/
namespace OnePatch.Physical.Geometry
open Concrete MeasureTheory Curvature Complex
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω : Set X} {s : Form X ι} {β : ι → X} {W : Coef X} {M σ h A : ℝ}

structure Original (s : Form X ι) (β : ι → X) (Ω : Set X)
    (M σ h A : ℝ) (f : Coef X) : Prop where
  jet : Jet Ω (full s β) 12 f (M*σ)
  imag : Jet Ω (tang s) 11 (f - Normal.conjugate f) (M*σ*(A+h))

structure TailData (s : Form X ι) (β : ι → X) (Ω : Set X) (W : Coef X)
    (M σ h A : ℝ) : Prop where
  hM : 1 ≤ M
  hσ : 0 ≤ σ
  hσ' : σ ≤ 1
  hh : 0 ≤ h
  hh' : h ≤ 1
  ha : 0 ≤ A
  ha' : A ≤ M
  radial : Jet Ω (full s β) 12 s.r M
  real : Normal.conjugate s.r = s.r
  slope : ∀ i, Jet Ω (full s β) 12 (s.b i) M
  phase : ∀ x ∈ tang s, Jet Ω (full s β) 11 (dc x W) M
  q : ∀ j, Original s β Ω M σ h A (s.q j)
  g₀ : ∀ i, Original s β Ω M σ h A (s.g i)
  c : ∀ j, Original s β Ω M σ h A (s.c j)

/-- Full and imaginary estimates on each monomial after reordering. -/
structure Ordered (s : Form X ι) (β : ι → X) (Ω : Set X)
    (K h A : ℝ) (f : Coef X) : Prop where
  jet : Jet Ω (full s β) 8 f K
  imag : Jet Ω (tang s) 8 (f - Normal.conjugate f) (K*(A+h))

theorem Original.product {f b : Coef X} (hf : Original s β Ω M σ h A f)
    (hb : PathBound Ω (full s β) 8 b (pathCap M 3) (A+h)) :
    Ordered s β Ω (tailCap M * σ) h A (f*b) := by
  have hf' := hf.jet.lower (show 8 ≤ 12 by decide)
  have ht := sub_full s β
  have h₁ := hf'.mul hb.jet
  refine ⟨h₁.mono ?_,?_⟩
  · rw [tailCap]
    linarith only [h₁.pos]
  · rcases hb.extra with he|he
    · rw [coeff_conj_mul,he,← sub_mul]
      have h₂ := (hf.imag.lower (show 8 ≤ 11 by decide)).mul (hb.jet.restrict ht)
      apply h₂.mono
      rw [tailCap]
      linarith only [h₂.pos]
    · have h₂ := (hf'.mul he).restrict ht
      apply (h₂.sub h₂.conj).mono
      rw [tailCap]
      exact le_of_eq (by ring)

namespace TailData
variable (d : TailData s β Ω W M σ h A)
include d

theorem initial (i : Normal.Branch ι) :
    PathBound Ω (full s β) 11 (Normal.factors s A W i).b (pathCap M 0) (A+h) := by
  have aux (x : X) (hx : x ∈ tang s) :
      PathBound Ω (full s β) 11 (Normal.shift A W x) (pathCap M 0) (A+h) :=
    path_shift d.hM d.ha d.ha' d.hh (d.phase x hx)
  have h₁ : PathBound Ω (full s β) 11 1 (pathCap M 0) (A+h) := path_one d.hM
  rcases i with _ | b | ⟨k,b⟩ | _ | ⟨⟨k,_⟩,b⟩ | _
  · exact aux _ (tangS s)
  · cases b
    · exact aux _ (tangY s)
    · exact h₁
  · cases b
    · exact aux _ (tangZ s k)
    · exact h₁
  · exact path_real d.hM (d.radial.lower (by decide)) d.real
  · cases b
    · exact aux _ (tangU s k)
    · exact h₁
  · exact h₁

theorem multiplier (i : Normal.Index ι) :
    PathBound Ω (full s β) 8 (Normal.coeff h (dc s.T) (Normal.shift A W s.T)
      (Normal.factors s A W i.1).b i.2) (pathCap M 3) (A+h) :=
  path_bound_eight d.hM d.ha d.ha' d.hh d.hh' (sub_full s β (tangT s))
    ((d.phase _ (tangT s)).scaleI d.ha) (d.initial i.1) (Normal.order_le i.1) i.2

theorem original (i : Normal.Tail ι) :
    Original s β Ω M σ h A (Normal.factors s A W (Normal.embed i)).a := by
  rcases i with j | ⟨j,b⟩ | j
  · exact d.q j
  · cases b <;> exact d.g₀ j
  · exact d.c j

theorem left (i : Normal.Branch ι) :
    Jet Ω (full s β) 8 (Normal.factors s A W i).a M := by
  have h₁ := (Jet.one Ω (full s β) 8).mono d.hM
  rcases i with _ | b | ⟨j,b⟩ | j
  · exact h₁
  · cases b <;> exact h₁.neg
  · cases b <;> exact (d.slope j).lower (by decide)
  · exact ((d.original j).jet.lower (by decide)).mono
      (mul_le_of_le_one_right (zero_le_one.trans d.hM) d.hσ')

variable [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  (μ : Measure X) [μ.IsAddHaarMeasure]

theorem y (i : Normal.Index ι) (c : ℝ) :
    Jet Ω (full s β) 3 (Normal.entry s A W μ Ω h i c).a (tailCap M) := by
  have he := (d.left i.1).mul (d.multiplier i).jet
  apply (he.lower (show 3 ≤ 8 by decide)).mono
  rw [tailCap]
  linarith only [he.pos]

theorem ordered (i : Normal.TailIdx ι) :
    Ordered s β Ω (tailCap M * σ) h A
      (Normal.remainder (μ := μ) (Ω := Ω) s h A W i).a :=
  (d.original i.1).product (d.multiplier ⟨Normal.embed i.1,i.2⟩)

end TailData
end
end OnePatch.Physical.Geometry
