import TermBounds
import PhysicalRows

namespace OnePatch.Physical
open Concrete MeasureTheory Curvature Model Perturbation
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {Ω : Set X} {s : Form X ι} {w : Test μ Ω} {h δ B A : ℝ}

/-- A bound certified by the original inductive estimate calculus. -/
def Price (T : Diff (mult μ Ω)) (w : Test μ Ω) (h : ℝ) (F G : Op (Test μ Ω)) (b : ℝ) :=
  ∃ r, Estimate (T := T) w h F G r ∧ r ≤ b

variable {T : Diff (mult μ Ω)} {F G H : Op (Test μ Ω)} {r t : ℝ}

theorem Price.mono (p : Price T w h F G r) (e : r ≤ t) : Price T w h F G t :=
  let ⟨c,hc,hc'⟩ := p
  ⟨c,hc,hc'.trans e⟩

theorem Price.flip (p : Price T w h F G r) : Price T w h G F r :=
  let ⟨c,hc,hc'⟩ := p
  ⟨c,hc.flip,hc'⟩

theorem Price.add (p : Price T w h F H r) (q : Price T w h G H t) :
    Price T w h (F+G) H (r+t) :=
  let ⟨c,hc,hc'⟩ := p
  let ⟨d,hd,hd'⟩ := q
  ⟨c+d,hc.add hd,add_le_add hc' hd'⟩

theorem Price.sum {α : Type*} [Fintype α] {f : α → Op (Test μ Ω)} {c : α → ℝ}
    (p : ∀ i, Price T w h (f i) G (c i)) :
    Price T w h (∑ i, f i) G (∑ i, c i) := by
  let e := (Fintype.equivFin α).symm
  choose b hb hb' using p
  refine ⟨∑ i, b i, ?_, Finset.sum_le_sum (fun i _ => hb' i)⟩
  rw [← Equiv.sum_comp e f,← Equiv.sum_comp e b]
  exact Estimate.sum fun i => hb (e i)

def longitudinal (s : Form X ι) (h : ℝ) (F : Op (Test μ Ω)) :=
  F = 1 ∨ F = D (coord μ Ω s.Y) h

structure ModelMon (s : Form X ι) (p : Mon μ Ω s h) : Prop extends SmoothMon s p where
  select : light s h p.X.op ∨
    (p.n = 0 ∧ vanishesOn Ω (dc s.T p.a) ∧ vanishesOn Ω (dc s.Y p.a))

variable {p q : Mon μ Ω s h}

theorem bare_bound (hq : SmoothMon s q) (hw : Samples (D (coord μ Ω s.T) h) (q.X.op w) 6 B) :
    ‖q.bare w‖ ≤ B := by
  rw [Term.bare,(q.radial.pow_right q.n).eq,Module.End.mul_apply]
  exact hw _ (hq.order.trans (by decide))

theorem pair_price (hp : SmoothMon s p) (hq : SmoothMon s q)
    (hw : ‖w‖ ≤ B) (hx : Samples (D (coord μ Ω s.T) h) (p.X.op w) 6 B)
    (hy : Samples (D (coord μ Ω s.T) h) (q.X.op w) 6 B) :
    Price (coord μ Ω s.T) w h p.op q.op (34*p.c*q.c*B^2) := by
  refine ⟨_,Estimate.term p q hw (hp.data hq hx) (hq.data hp hy),?_⟩
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ q.pos
  apply mul_le_mul_of_nonneg_right _ p.pos
  have h₁ := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hp.order
  have h₂ := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hq.order
  linarith only [h₁,h₂]

theorem long_price (hp : ModelMon s p) (hq : SmoothMon s q) (hl : longitudinal s h q.X.op)
    (hw : SampleSet s w h δ B) :
    Price (coord μ Ω s.T) w h p.op q.op (34*p.c*q.c*B^2) := by
  have hq' : light s h q.X.op := hl.imp_right Or.inl
  have hx := sample_ord hw hq'
  rcases hp.select with ho|⟨hn,ht,hy⟩
  · exact pair_price hp.toSmoothMon hq hw.base.base (sample_ord hw ho) hx
  have hc : Commute (mult μ Ω p.a) q.X.op := by
    rcases hl with he|he
    · rw [he]; exact Commute.one_right _
    · rw [he]; exact radial_frozen_comm (coord μ Ω s.Y) h hy
  have hf : Commute (mult μ Ω p.a) q.bare :=
    hc.mul_right ((radial_frozen_comm (coord μ Ω s.T) h ht).pow_right _)
  have he : p.op = mult μ Ω p.a * p.X.op := by rw [Term.op,Term.bare,hn,pow_zero,mul_one]
  rw [he]
  have hu : Commute p.X.op q.bare :=
    (axes_commute hp.dir hq.dir).mul_right (p.radial.pow_right _)
  refine ⟨_,Estimate.transport p.X p.pos q.pos hp.toSmoothMon.bound
    (hq.diff hp.toSmoothMon) hu hf hw.base.base (bare_bound hq hx),?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left p.pos (by norm_num)) q.pos)
    (sq_nonneg _)

theorem price_S (S : Direction (mult μ Ω) h) (hS : S.op = D (coord μ Ω s.S) h)
    (hd : S.d = dc s.S) (hq : SmoothMon s q) (hl : light s h q.X.op)
    (hw : SampleSet s w h δ B) :
    Price (coord μ Ω s.T) w h S.op q.op (q.c*B^2) := by
  have hc : Commute S.op q.bare := by
    rw [hS]
    exact (hq.mom s.S).mul_right ((commute_D μ Ω s.S s.T h).pow_right _)
  have hda : Bound (mult μ Ω) (S.d q.a) q.c := by rw [hd]; exact bound_mult hq.along
  exact ⟨_,Estimate.single S q.pos hda hc hw.base.base (bare_bound hq (sample_ord hw hl)),le_rfl⟩

end
end OnePatch.Physical
