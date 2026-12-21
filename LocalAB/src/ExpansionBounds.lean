import ExplicitExpansion

/-! The order and derivative directions of every term in the explicit
expansion. The analytic assumptions below bound only the coefficients.
In particular no slope cost is charged to any weight term. -/
namespace OnePatch.Physical.Normal
open Concrete MeasureTheory Curvature Complex Perturbation
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure] {Ω : Set X} {h A : ℝ}

def Directions (s : Form X ι) (D : Direction (mult μ Ω) h) : Prop :=
  D.d = 0 ∨ D.d = dc s.Y ∨ (∃ i, D.d = dc (s.U i)) ∨ ∃ i, D.d = dc (s.Z i)

def Low (s : Form X ι) (D : Direction (mult μ Ω) h) : Prop :=
  light s h D.op ∧ Directions s D

def Short (s : Form X ι) (t : Mon μ Ω s h) : Prop :=
  t.n ≤ 3 ∧ Low s t.X

variable {s : Form X ι}

theorem Short.smooth {t : Mon μ Ω s h} (ht : Short s t)
    (hc : AxialBlock.Coeff s Ω t.a t.c) : SmoothMon s t :=
  ⟨ht.1,.inl ht.2.1,hc.radial,ht.2.2,hc.along,hc.Y,hc.U,hc.Z⟩

theorem low_one : Low s (unitDir (mult μ Ω) h) := ⟨.inl rfl,.inl rfl⟩

theorem Low.adjoint {t : Mon μ Ω s h} (hx : Low s t.X) (i : Bool × Path t.n) (c : ℝ) :
    Low s (adjTerm t i c).X := by
  unfold adjTerm
  dsimp only
  split
  · exact hx
  · exact low_one

theorem Short.adjoint {t : Mon μ Ω s h} (ht : Short s t) (i : Bool × Path t.n) (c : ℝ) :
    Short s (adjTerm t i c) :=
  ⟨(adj_order _ _ _).trans ht.1,Low.adjoint (t := t) ht.2 i c⟩

theorem adj_cost {t : Mon μ Ω s h} (i : Bool × Path t.n) (c : ℝ) :
    (adjTerm t i c).c = |c| := by
  unfold adjTerm
  dsimp only
  split <;> rfl

variable [FiniteDimensional ℝ X]

theorem low_Y : Low s (axis μ Ω h (some s.Y)) :=
  ⟨.inr (.inl rfl),.inr (.inl rfl)⟩

theorem low_U (j : ι) : Low s (axis μ Ω h (some (s.U j))) :=
  ⟨.inr (.inr ⟨j,rfl⟩),.inr (.inr (.inl ⟨j,rfl⟩))⟩

section
variable (s) (A : ℝ) (W : Coef X) (μ : Measure X) [μ.IsAddHaarMeasure] (Ω : Set X) (h : ℝ)

theorem tail_low (j : Tail ι) :
    Low s (axis μ Ω h (factors s A W (embed j)).x) := by
  rcases j with _ | ⟨⟨k,_⟩,b⟩ | _
  · exact low_one
  · cases b
    · exact low_one
    · exact low_U k
  · exact low_one

theorem entry_dir (j : Branch ι) :
    let D := axis μ Ω h (factors s A W j).x
    admissible s h D.op ∧ Directions s D := by
  have aux {D : Direction (mult μ Ω) h} (hx : Low s D) :
      admissible s h D.op ∧ Directions s D := ⟨.inl hx.1,hx.2⟩
  rcases j with _ | b | ⟨k,b⟩ | j
  · exact aux low_one
  · cases b
    · exact aux low_one
    · exact aux low_Y
  · cases b
    · exact aux low_one
    · exact ⟨.inr ⟨k,rfl⟩,.inr (.inr (.inr ⟨k,rfl⟩))⟩
  · exact aux (tail_low s A W μ Ω h j)

theorem smooth_entry (i : Index ι) (c : ℝ)
    (hc : AxialBlock.Coeff s Ω (entry s A W μ Ω h i c).a (entry s A W μ Ω h i c).c) :
    SmoothMon s (entry s A W μ Ω h i c) :=
  let hd := entry_dir s A W μ Ω h i.1
  ⟨entry_order _ _ _ _ _ _ _ _,hd.1,hc.radial,hd.2,hc.along,hc.Y,hc.U,hc.Z⟩

theorem short_rem (i : TailIdx ι) : Short s (remainder (μ := μ) (Ω := Ω) s h A W i) :=
  ⟨rem_order _ _ _ _ _,tail_low s A W μ Ω h i.1⟩

end

def Along (s : Form X ι) (t : Mon μ Ω s h) : Prop :=
  Short s t ∧ longitudinal s h t.X.op

theorem mono_along (b : Coef X) (c : ℝ) {n : ℕ} (hn : n ≤ 3) :
    Along s (mono (μ := μ) (Ω := Ω) h s.T none n b c) :=
  ⟨⟨hn,low_one⟩,.inl rfl⟩

theorem mono_Y (b : Coef X) (c : ℝ) {n : ℕ} (hn : n ≤ 3) :
    Along s (mono (μ := μ) (Ω := Ω) h s.T (some s.Y) n b c) :=
  ⟨⟨hn,low_Y⟩,.inr rfl⟩

variable [Fintype ι]

section
variable (s) (F : Model.Frame ι (mult μ Ω)) (h A : ℝ) (φ W : Coef X)

theorem along_f (b : ℝ) (i : Unit) : Along s (fWeight s F h A W b i) :=
  mono_along _ _ (n := 0) (by decide)

theorem along_g (d : Unit ⊕ Bool → ℝ) (i : Unit ⊕ Bool) :
    Along s (gWeight s F h A φ W d i) := by
  rcases i with _ | b
  · exact mono_along _ _ (n := 0) (by decide)
  · cases b
    · exact mono_along _ _ (n := 1) (by decide)
    · exact mono_Y _ _ (n := 0) (by decide)

theorem along_z (m : Bool × Bool → ℝ) (i : Bool × Bool) :
    Along s (zBase s F h A W m i) := by
  rcases i with ⟨b,c⟩
  cases b <;> cases c
  · exact mono_along _ _ (n := 1) (by decide)
  · exact mono_Y _ _ (n := 0) (by decide)
  · exact mono_along _ _ (n := 0) (by decide)
  · exact mono_Y _ _ (n := 1) (by decide)

theorem short_z (m : Bool × Bool → ℝ) (r : DualTail (μ := μ) (Ω := Ω) s h A W → ℝ)
    (i : (Bool × Bool) ⊕ DualTail (μ := μ) (Ω := Ω) s h A W) :
    Short s (z s F h A W m r i) := by
  cases i with
  | inl j => exact (along_z s F h A W m j).1
  | inr j => exact (short_rem s A W μ Ω h j.1).adjoint j.2 (r j)

end

/-- Only the spray is charged for slope derivatives. -/
def slopeCost {γ κ : Type*} (c : κ → ℝ) : γ ⊕ κ → ℝ :=
  Sum.elim (fun _ => 0) (fun i => |c i|)

omit [Fintype ι] in
theorem pert_pair {γ : Type*} [Fintype γ] (W : Coef X)
    (w : γ → Mon μ Ω s h) (hw : ∀ i, Along s (w i))
    (a b : ℂ) (c : DualTail (μ := μ) (Ω := Ω) s h A W → ℝ)
    (hc : ∀ i, let t := Sum.elim w (paired (remainder s h A W) a b c) i
               AxialBlock.Coeff s Ω t.a t.c) :
    Pert s (Sum.elim w (paired (remainder s h A W) a b c)) (slopeCost c) := by
  have hs (i) : Short s (Sum.elim w (paired (remainder s h A W) a b c) i) := by
    cases i with
    | inl i => exact (hw i).1
    | inr i => exact (short_rem s A W μ Ω h i.1).adjoint i.2 (c i)
  refine ⟨fun i => (hs i).smooth (hc i),fun i => (hs i).2.1,?_,?_⟩
  · rintro (i|i)
    · exact le_rfl
    · exact abs_nonneg _
  · rintro (i|i)
    · exact .inl (hw i).2
    · exact .inr (adj_cost (t := remainder (μ := μ) (Ω := Ω) s h A W i.1) i.2 (c i)).le

variable {β : ι → X} [DecidableEq ι] (a : Chart μ Ω s β) (φ W : Coef X) {K₀ L₀ : ℝ}
  (hr : Reality a.frame W) (hK : 0 ≤ K₀) (hL : 0 ≤ L₀)
  (p : Prices μ Ω s h A W)

def df {W : Coef X} (p : Prices μ Ω s h A W) : Unit ⊕ DualTail (μ := μ) (Ω := Ω) s h A W → ℝ :=
  slopeCost p.c

def dg {W : Coef X} (p : Prices μ Ω s h A W) : (Unit ⊕ Bool) ⊕ DualTail (μ := μ) (Ω := Ω) s h A W → ℝ :=
  slopeCost p.e

local notation "E" => (expansion a φ W hr hK hL p)

theorem expansion_f (hc : ∀ i, AxialBlock.Coeff s Ω ((E).f i).a ((E).f i).c) :
    Pert s (E).f (df p) :=
  pert_pair W (fWeight s a.frame h A W p.b) (along_f s a.frame h A W p.b)
    (1/2) (star (1/2)) p.c hc

theorem expansion_g (hc : ∀ i, AxialBlock.Coeff s Ω ((E).g i).a ((E).g i).c) :
    Pert s (E).g (dg p) :=
  pert_pair W (gWeight s a.frame h A φ W p.d) (along_g s a.frame h A φ W p.d)
    (-I/2) (star (-I/2)) p.e hc

theorem expansion_z (hc : ∀ i, AxialBlock.Coeff s Ω ((E).z i).a ((E).z i).c) :
    ∀ i, SmoothMon s ((E).z i) :=
  fun i => (short_z s a.frame h A W p.m p.r i).smooth (hc i)

theorem expansion_lightZ : ∀ i, light s h ((E).z i).X.op :=
  fun i => (short_z s a.frame h A W p.m p.r i).2.1

theorem expansion_y (hc : ∀ i, AxialBlock.Coeff s Ω ((E).y i).a ((E).y i).c) :
    ∀ i, SmoothMon s ((E).y i) :=
  fun i => smooth_entry s A W μ Ω h i (p.y i) (hc i)

end
end OnePatch.Physical.Normal
