import SampleSet

namespace OnePatch.Physical
open Concrete MeasureTheory Curvature Model Perturbation
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {Ω : Set X} {s : Form X ι} {w : Test μ Ω} {h δ B A : ℝ}

abbrev Mon (μ : Measure X) [μ.IsAddHaarMeasure] (Ω : Set X) (s : Form X ι) (h : ℝ) :=
  Term (coord μ Ω s.T) h

def light (s : Form X ι) (h : ℝ) (F : Op (Test μ Ω)) : Prop :=
  F = 1 ∨ F = D (coord μ Ω s.Y) h ∨ ∃ i, F = D (coord μ Ω (s.U i)) h

def admissible (s : Form X ι) (h : ℝ) (F : Op (Test μ Ω)) : Prop :=
  light s h F ∨ ∃ i, F = D (coord μ Ω (s.Z i)) h

structure SmoothMon (s : Form X ι) (p : Mon μ Ω s h) : Prop where
  order : p.n ≤ 3
  dir : admissible s h p.X.op
  radial : ∀ j ≤ 3, sizeOn Ω ((dc s.T ^ j) p.a) p.c
  axis : p.X.d = 0 ∨ p.X.d = dc s.Y ∨ (∃ i, p.X.d = dc (s.U i)) ∨ ∃ i, p.X.d = dc (s.Z i)
  along : sizeOn Ω (dc s.S p.a) p.c
  Y : sizeOn Ω (dc s.Y p.a) p.c
  U : ∀ i, sizeOn Ω (dc (s.U i) p.a) p.c
  Z : ∀ i, sizeOn Ω (dc (s.Z i) p.a) p.c

theorem samples_le {t : Op (Test μ Ω)} {u : Test μ Ω} {n m : ℕ} {C : ℝ}
    (a : Samples t u n B) (hn : m ≤ n) (hc : B ≤ C) : Samples t u m C :=
  fun j hj => (a j (hj.trans hn)).trans hc

theorem sample_ord (a : SampleSet s w h δ B) {F : Op (Test μ Ω)} (hf : light s h F) :
    Samples (D (coord μ Ω s.T) h) (F w) 6 B := by
  rcases hf with rfl|rfl|⟨i,rfl⟩
  · exact a.base
  · exact a.Y
  · exact a.U i

theorem sample_any (a : SampleSet s w h δ B) (hd : 0 < δ) (hd' : δ ≤ 1)
    {F : Op (Test μ Ω)} (hf : admissible s h F) :
    Samples (D (coord μ Ω s.T) h) (F w) 6 (B/δ) := by
  rcases hf with hf|⟨i,rfl⟩
  · exact samples_le (sample_ord a hf) le_rfl
      (le_div_self (le_trans (norm_nonneg _) a.base.base) hd hd')
  · exact a.Z i

theorem is_momentum {F : Op (Test μ Ω)} (hf : admissible s h F) :
    F = 1 ∨ ∃ x, F = D (coord μ Ω x) h := by
  rcases hf with (h₁|h₂|⟨i,h₃⟩)|⟨i,h₄⟩
  · exact Or.inl h₁
  · exact Or.inr ⟨_,h₂⟩
  · exact Or.inr ⟨_,h₃⟩
  · exact Or.inr ⟨_,h₄⟩

theorem axes_commute {F G : Op (Test μ Ω)} (hf : admissible s h F) (hg : admissible s h G) :
    Commute F G := by
  rcases is_momentum hf with rfl|⟨x,rfl⟩
  · exact Commute.one_left _
  rcases is_momentum hg with rfl|⟨y,rfl⟩
  · exact Commute.one_right _
  exact commute_D μ Ω x y h

variable {p r : Mon μ Ω s h}
theorem SmoothMon.bound (hp : SmoothMon s p) : Bound (mult μ Ω) p.a p.c :=
  bound_mult (by simpa using hp.radial 0 (by decide))

theorem SmoothMon.diff (hp : SmoothMon s p) (hr : SmoothMon s r) :
    Bound (mult μ Ω) (r.X.d p.a) p.c := by
  rcases hr.axis with he|he|⟨i,he⟩|⟨i,he⟩
  · rw [he]
    intro x
    simpa using mul_nonneg p.pos (norm_nonneg x)
  · rw [he]; exact bound_mult hp.Y
  · rw [he]; exact bound_mult (hp.U i)
  · rw [he]; exact bound_mult (hp.Z i)

theorem SmoothMon.data (hp : SmoothMon s p) (hr : SmoothMon s r)
    (hx : Samples (D (coord μ Ω s.T) h) (p.X.op w) 6 B) : p.Data r w B := by
  have h₁ := hp.order
  have h₂ := hr.order
  exact ⟨axes_commute hp.dir hr.dir,fun i hi => bound_mult (hp.radial i (hi.trans h₂)),
    hp.diff hp,hp.diff hr,samples_le hx (by omega) le_rfl⟩

theorem SmoothMon.mom (hp : SmoothMon s p) (x : X) :
    Commute (D (coord μ Ω x) h) p.X.op := by
  rcases is_momentum hp.dir with he|⟨y,he⟩
  · rw [he]; exact Commute.one_right _
  · rw [he]; exact commute_D μ Ω x y h

end
end OnePatch.Physical
