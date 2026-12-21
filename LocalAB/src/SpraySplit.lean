import WeightSplit

/-! Real and imaginary perturbations for the complete polynomial spray.
Only exact algebraic identities enter this decomposition. -/
namespace OnePatch.Physical.Normal
open Concrete MeasureTheory Curvature Complex Perturbation
noncomputable section

abbrev Tail (ι : Type*) := Fin 4 ⊕ ((ι × Fin 3) × Bool) ⊕ Fin 3

def embed {ι : Type*} (j : Tail ι) : Branch ι := .inr (.inr (.inr j))

abbrev TailIdx (ι : Type*) := (i : Tail ι) × Path (order (embed i))

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [BorelSpace X] [FiniteDimensional ℝ X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {Ω : Set X} (s : Form X ι) (F : Model.Frame ι (mult μ Ω)) (h A : ℝ)
  (φ₀ φ : Coef X)

def remainder (i : TailIdx ι) : Term (coord μ Ω s.T) h :=
  entry s A φ μ Ω h ⟨embed i.1,i.2⟩ 0

theorem rem_order (i : TailIdx ι) : (remainder (μ := μ) (Ω := Ω) s h A φ i).n ≤ 3 :=
  entry_order _ _ _ _ _ _ _ _

variable [Fintype ι]

set_option maxHeartbeats 800000 in
theorem tail_expansion :
    physical s μ Ω h A φ =
      principal s h A φ + block (remainder (μ := μ) (Ω := Ω) s h A φ) := by
  rw [block,Fintype.sum_sigma]
  have h₁ (j : Tail ι) :
      (∑ p, (remainder (μ := μ) (Ω := Ω) s h A φ ⟨j,p⟩).op) =
        rawOp A φ μ Ω h s.T (order (embed j)) (factors s A φ (embed j)) :=
    sum_entry s A φ μ Ω h (fun _ => 0) (embed j)
  simp_rw [h₁]
  -- Reduce only the three tail branches. This avoids generating a second
  -- set of private equation lemmas for the full branch matcher on replay.
  have o₁ (j : Fin 4) : order (embed (ι := ι) (.inl j)) = j.val := rfl
  have o₂ (p : (ι × Fin 3) × Bool) : order (embed (.inr (.inl p))) = p.1.2.val := rfl
  have o₃ (j : Fin 3) : order (embed (ι := ι) (.inr (.inr j))) = j.val := rfl
  have f₁ (j : Fin 4) : factors s A φ (embed (.inl j)) = ⟨s.q j,s.r,none⟩ := rfl
  have f₂ (p : (ι × Fin 3) × Bool) : factors s A φ (embed (.inr (.inl p))) =
      split A φ (s.g p.1) (s.U p.1.1) p.2 := rfl
  have f₃ (j : Fin 3) : factors s A φ (embed (.inr (.inr j))) = ⟨s.c j,1,none⟩ := rfl
  simp only [Tail,Fintype.sum_sum_type,Fintype.sum_prod_type,o₁,o₂,o₃,f₁,f₂,f₃]
  simp_rw [sum_split,raw_unit]
  simp only [principal,physical,map_one,mul_one,add_assoc,Fintype.sum_prod_type]

abbrev DualTail := Dual (remainder (μ := μ) (Ω := Ω) s h A φ)

def f (b : ℝ) (c : DualTail (μ := μ) (Ω := Ω) s h A φ → ℝ) :=
  Sum.elim (fWeight s F h A φ b) (fSpray (remainder s h A φ) c)

def g (d : Unit ⊕ Bool → ℝ) (e : DualTail (μ := μ) (Ω := Ω) s h A φ → ℝ) :=
  Sum.elim (gWeight s F h A φ₀ φ d) (gSpray (remainder s h A φ) e)

theorem f_eq (b : ℝ) (c : DualTail (μ := μ) (Ω := Ω) s h A φ → ℝ) :
    block (f s F h A φ b c) = mult μ Ω (aReal s F A φ) + block (fSpray (remainder s h A φ) c) := by
  rw [← fWeight_eq s F h A φ b]
  simp only [f,block,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem g_eq (d : Unit ⊕ Bool → ℝ) (e : DualTail (μ := μ) (Ω := Ω) s h A φ → ℝ) :
    block (g s F h A φ₀ φ d e) = gOp s F h A φ₀ φ + block (gSpray (remainder s h A φ) e) := by
  rw [← gWeight_eq s F h A φ₀ φ d]
  simp only [g,block,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem physical_split (he : Matches s F) (b : ℝ) (d : Unit ⊕ Bool → ℝ)
    (c e : DualTail (μ := μ) (Ω := Ω) s h A φ → ℝ) :
    physical s μ Ω h A φ =
      plus (F.U h + block (f s F h A φ b c)) (F.V h A φ₀ + block (g s F h A φ₀ φ d e)) := by
  rw [tail_expansion,principal_split s F h A φ₀ φ he,
    ← split_block (remainder s h A φ) c e,f_eq,g_eq]
  simp only [plus, smul_add]
  abel

end
end OnePatch.Physical.Normal

