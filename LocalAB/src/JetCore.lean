import OrderedChoice
import SprayIncrement

namespace OnePatch.Physical.Geometry
open Concrete MeasureTheory Curvature Model Perturbation
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω D D' : Set X} {s : Form X ι} {β : ι → X} {w f g : Coef X}
  {n m : ℕ} {x : X} {K L : ℝ}


def tang (s : Form X ι) : Set X :=
  {v | v = s.S ∨ v = s.T ∨ v = s.Y ∨ (∃ i, v = s.Z i) ∨ (∃ i, v = s.U i)}
def full (s : Form X ι) (β : ι → X) : Set X := tang s ∪ Set.range β

theorem tangS (s : Form X ι) : s.S ∈ tang s := Or.inl rfl
theorem tangT (s : Form X ι) : s.T ∈ tang s := Or.inr (Or.inl rfl)
theorem tangY (s : Form X ι) : s.Y ∈ tang s := Or.inr (Or.inr (Or.inl rfl))
theorem tangZ (s : Form X ι) (i : ι) : s.Z i ∈ tang s := by
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i,rfl⟩)))
theorem tangU (s : Form X ι) (i : ι) : s.U i ∈ tang s := by
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i,rfl⟩)))
theorem sub_full (s : Form X ι) (β : ι → X) : tang s ⊆ full s β := Set.subset_union_left
theorem fullB (s : Form X ι) (β : ι → X) (i : ι) : β i ∈ full s β := Or.inr ⟨i,rfl⟩

/-- A common bound for directional derivatives in a fixed set of directions. -/
structure Jet (Ω D : Set X) (n : ℕ) (f : Coef X) (K : ℝ) : Prop where
  pos : 0 ≤ K
  bound : ∀ l : List X, l.length ≤ n → (∀ y ∈ l, y ∈ D) →
    sizeOn Ω (l.foldl (fun a y => dc y a) f) K

theorem Jet.size (p : Jet Ω D n f K) : sizeOn Ω f K :=
  p.bound [] (Nat.zero_le _) (by simp)

theorem Jet.mono (p : Jet Ω D n f K) (hk : K ≤ L) : Jet Ω D n f L :=
  ⟨p.pos.trans hk,fun l hl hd y hy => (p.bound l hl hd y hy).trans hk⟩

theorem Jet.lower (p : Jet Ω D n f K) (hm : m ≤ n) : Jet Ω D m f K :=
  ⟨p.pos,fun l hl hd => p.bound l (hl.trans hm) hd⟩

theorem Jet.restrict (p : Jet Ω D n f K) (he : D' ⊆ D) : Jet Ω D' n f K :=
  ⟨p.pos,fun l hl hd => p.bound l hl (fun y hy => he (hd y hy))⟩

theorem Jet.deriv (p : Jet Ω D (n+1) f K) (hx : x ∈ D) : Jet Ω D n (dc x f) K := by
  refine ⟨p.pos, fun l hl hd => p.bound (x::l) (Nat.succ_le_succ hl) ?_⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl|h
  · exact hx
  · exact hd y h

theorem Jet.of_succ (hk : 0 ≤ K) (hf : sizeOn Ω f K)
    (hd : ∀ y ∈ D, Jet Ω D n (dc y f) K) : Jet Ω D (n+1) f K := by
  refine ⟨hk,?_⟩
  rintro (_|⟨y,l⟩) hl hy
  · exact hf
  · exact (hd y (hy y (List.mem_cons_self ..))).bound l (Nat.le_of_succ_le_succ hl)
      (fun z hz => hy z (List.mem_cons_of_mem _ hz))

theorem Jet.of_zero (hk : 0 ≤ K) (hf : sizeOn Ω f K) : Jet Ω D 0 f K := by
  refine ⟨hk,?_⟩
  rintro (_|⟨y,l⟩) hl _
  · exact hf
  · simp at hl

theorem Jet.induct (hk : 0 ≤ K) (hf : sizeOn Ω f K)
    (hd : ∀ m, n = m+1 → ∀ y ∈ D, Jet Ω D m (dc y f) K) : Jet Ω D n f K := by
  cases n with
  | zero => exact of_zero hk hf
  | succ m => exact of_succ hk hf (hd m rfl)

theorem Jet.zero (Ω D : Set X) (n : ℕ) : Jet Ω D n 0 0 := by
  induction n with
  | zero => exact of_zero le_rfl (fun _ _ => (norm_zero (E := ℂ)).le)
  | succ n ih =>
    exact of_succ le_rfl (fun _ _ => (norm_zero (E := ℂ)).le)
      (fun y _ => by rw [map_zero]; exact ih)

theorem dc_one (y : X) : dc y (1 : Coef X) = 0 := by
  apply Subtype.ext
  funext z
  change fderiv ℝ (fun _ : X => (1:ℂ)) z y = 0
  rw [fderiv_const_apply]
  rfl

theorem Jet.one (Ω D : Set X) (n : ℕ) : Jet Ω D n 1 1 := by
  refine induct zero_le_one (fun _ _ => (norm_one (α := ℂ)).le) ?_
  intro m _ y _
  rw [dc_one]
  exact (zero Ω D m).mono zero_le_one

end
end OnePatch.Physical.Geometry

