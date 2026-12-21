import TailData
import PathAdjoint

/-! Pair the nondifferentiated term with its conjugate *before*
estimating it. The remaining adjoint terms already have a factor h,
and the beta derivatives of coefficients need no imaginary gain. -/
namespace OnePatch.Physical.Geometry
open Concrete MeasureTheory Curvature Complex Perturbation
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {Ω : Set X} {s : Form X ι} {β : ι → X} {W : Coef X} {M σ h A K : ℝ}
  {p : Mon μ Ω s h}

theorem pair_real_top (c : ℝ) :
    (Normal.pair p (1/2) (conj (1/2)) (Normal.top p.n) c).a =
      (1/2:ℂ) • (p.a + Normal.conjugate p.a) := by
  simp only [Normal.pair_top,map_div₀,map_one,map_ofNat,smul_add]

theorem pair_imag_top (c : ℝ) :
    (Normal.pair p (-I/2) (conj (-I/2)) (Normal.top p.n) c).a =
      (-I/2:ℂ) • (p.a - Normal.conjugate p.a) := by
  simp only [Normal.pair_top,map_div₀,map_neg,conj_I,map_ofNat,neg_neg,smul_sub]
  module

theorem pair_off {i : Bool × Normal.Path p.n} (hs : i ≠ Normal.top p.n) (a b : ℂ) (c : ℝ) :
    (Normal.pair p a b i c).a = b • (Normal.adjTerm p i c).a := by
  simp only [Normal.pair,Normal.original,if_neg hs,smul_zero,zero_add]

theorem normal_axis (hp : Normal.Directions s p.X) :
    p.X.d = 0 ∨ ∃ x ∈ full s β, p.X.d = dc x := by
  rcases hp with h₀ | hy | ⟨i,hu⟩ | ⟨j,hz⟩
  · exact .inl h₀
  · exact .inr ⟨_,sub_full s β (tangY s),hy⟩
  · exact .inr ⟨_,sub_full s β (tangU s i),hu⟩
  · exact .inr ⟨_,sub_full s β (tangZ s j),hz⟩

theorem Ordered.star (hb : Ordered s β Ω K h A p.a) (hp : Normal.Short s p)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (i : Bool × Normal.Path p.n) (c : ℝ) :
    Jet Ω (full s β) 4 (Normal.adjTerm p i c).a K ∧
    (i ≠ Normal.top p.n → Jet Ω (full s β) 4 (Normal.adjTerm p i c).a (h*K)) :=
  adjoint_bounds hh hh' (sub_full s β (tangT s)) hp.1 hb.jet
    (normal_axis (p := p) hp.2.2) i c

theorem Ordered.pair_real (hb : Ordered s β Ω K h A p.a) (hp : Normal.Short s p)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (i : Bool × Normal.Path p.n) (c : ℝ) :
    Jet Ω (tang s) 3 (Normal.pair p (1/2) (conj (1/2)) i c).a K := by
  have hK := hb.jet.pos
  by_cases he : i = Normal.top p.n
  · subst i
    rw [pair_real_top]
    have h₁ := (hb.jet.restrict (sub_full s β)).lower (show 3 ≤ 8 by decide)
    exact ((h₁.add h₁.conj).scale (1/2)).mono (by rw [half_norm]; linarith)
  · rw [pair_off he]
    have h₁ := (hb.star hp hh hh' i c).1
    have h₂ := (h₁.restrict (sub_full s β)).lower (show 3 ≤ 4 by decide)
    apply (h₂.scale _).mono
    rw [norm_conj,half_norm]
    linarith

theorem Ordered.pair_imag (hb : Ordered s β Ω K h A p.a) (hp : Normal.Short s p)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (ha : 0 ≤ A) (i : Bool × Normal.Path p.n) (c : ℝ) :
    Jet Ω (tang s) 3 (Normal.pair p (-I/2) (conj (-I/2)) i c).a (K*(A+h)) := by
  by_cases he : i = Normal.top p.n
  · subst i
    rw [pair_imag_top]
    have h₁ := hb.imag.lower (show 3 ≤ 8 by decide)
    apply (h₁.scale _).mono
    rw [halfI_norm]
    linarith only [h₁.pos]
  · rw [pair_off he]
    have h₁ := (hb.star hp hh hh' i c).2 he
    have h₂ := (h₁.restrict (sub_full s β)).lower (show 3 ≤ 4 by decide)
    apply (h₂.scale _).mono
    rw [norm_conj,halfI_norm]
    linarith only [h₁.pos,mul_nonneg hb.jet.pos ha]

end
end OnePatch.Physical.Geometry
