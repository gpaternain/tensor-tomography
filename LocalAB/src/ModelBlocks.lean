import RowsFromSamples
import Prices

/-! Normal ordered model operators. The transverse terms have radial
order zero and their coefficients are independent of r and Y. -/
namespace OnePatch.Physical.AxialBlock
open Concrete MeasureTheory Curvature Model Perturbation
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure] {Ω : Set X}
    (s : Form X ι) (F : Frame ι (mult μ Ω))
    (h A : ℝ) (φ : Coef X) {K L : ℝ}

def u (hK : 0 ≤ K) : Unit ⊕ ι → Mon μ Ω s h
  | .inl _ => ⟨rowDir μ Ω h s.Y, -1, 1, K, hK, commute_D μ Ω s.Y s.T h⟩
  | .inr i => ⟨rowDir μ Ω h (s.Z i), F.u i, 0, K, hK, commute_D μ Ω (s.Z i) s.T h⟩

def v (hL : 0 ≤ L) : Bool ⊕ ι → Mon μ Ω s h
  | .inl true => ⟨rowDir μ Ω h s.Y, (A:ℂ) • dc s.T φ, 0, L, hL,
      commute_D μ Ω s.Y s.T h⟩
  | .inl false => ⟨unitDir (mult μ Ω) h, -((A:ℂ) • dc s.S φ), 0, L, hL,
      Commute.one_left _⟩
  | .inr i => ⟨rowDir μ Ω h (s.Z i), F.β i, 0, L, hL,
      commute_D μ Ω (s.Z i) s.T h⟩

theorem modelU [Fintype ι] (hK : 0 ≤ K)
    (hS : F.S = coord μ Ω s.S) (hT : F.T = coord μ Ω s.T)
    (hY : F.Y = coord μ Ω s.Y) (hZ : ∀ i, F.Z i = coord μ Ω (s.Z i)) :
    F.U h = D (coord μ Ω s.S) h + block (u s F h hK) := by
  simp only [Frame.U,hS,hT,hY,hZ,block,Fintype.sum_sum_type,Fintype.sum_unique,
    u,Term.op,Term.bare,rowDir,Perturbation.momentum,map_neg,map_one,pow_one,pow_zero,
    mul_one,neg_mul,one_mul]
  have ht : Commute (D (coord μ Ω s.Y) h) (D (coord μ Ω s.T) h) :=
    commute_D μ Ω s.Y s.T h
  rw [ht.eq]
  abel

theorem modelV [Fintype ι] (hL : 0 ≤ L)
    (hS : F.S = coord μ Ω s.S) (hT : F.T = coord μ Ω s.T)
    (hY : F.Y = coord μ Ω s.Y) (hZ : ∀ i, F.Z i = coord μ Ω (s.Z i)) :
    F.V h A φ = block (v s F h A φ hL) := by
  simp only [Frame.V,hS,hT,hY,hZ,block,Fintype.sum_sum_type,Fintype.sum_bool,
    v,Term.op,Term.bare,rowDir,Perturbation.momentum,unitDir,map_neg,map_smul,pow_zero,
    mul_one,smul_sub,smul_mul_assoc,sub_eq_add_neg]
  rw [smul_add,smul_neg]
  rfl

structure Coeff (s : Form X ι) (Ω : Set X) (f : Coef X) (K : ℝ) : Prop where
  radial : ∀ j ≤ 3, sizeOn Ω ((dc s.T ^ j) f) K
  along : sizeOn Ω (dc s.S f) K
  Y : sizeOn Ω (dc s.Y f) K
  U : ∀ i, sizeOn Ω (dc (s.U i) f) K
  Z : ∀ i, sizeOn Ω (dc (s.Z i) f) K

omit [FiniteDimensional ℝ X] in
theorem Coeff.model {p : Mon μ Ω s h} (hc : Coeff s Ω p.a p.c) (ho : p.n ≤ 3)
    (hd : admissible s h p.X.op)
    (ha : p.X.d = 0 ∨ p.X.d = dc s.Y ∨ (∃ i, p.X.d = dc (s.U i)) ∨ ∃ i, p.X.d = dc (s.Z i))
    (ht : light s h p.X.op ∨
      (p.n = 0 ∧ vanishesOn Ω (dc s.T p.a) ∧ vanishesOn Ω (dc s.Y p.a))) :
    ModelMon s p :=
  ⟨⟨ho,hd,hc.radial,ha,hc.along,hc.Y,hc.U,hc.Z⟩,ht⟩

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem minus_one (Ω : Set X) (hk : 1 ≤ K) : Coeff s Ω (-1) K := by
  have hd (x : X) : dc x (-1 : Coef X) = 0 := by
    rw [map_neg]
    apply Subtype.ext
    funext y
    change -(fderiv ℝ (fun _ : X => (1:ℂ)) y x) = 0
    rw [fderiv_const_apply]
    simp
  have h0 : sizeOn Ω 0 K := fun x _ =>
    (show ‖(0:ℂ)‖ ≤ K from (norm_zero.trans_le (zero_le_one.trans hk)))
  have h1 (x : X) : sizeOn Ω (dc x (-1 : Coef X)) K := by rw [hd]; exact h0
  refine ⟨?_,h1 _,h1 _,fun _ => h1 _,fun _ => h1 _⟩
  intro j _
  cases j with
  | zero =>
    rw [pow_zero,Module.End.one_apply]
    intro x _
    change ‖(-1:ℂ)‖ ≤ K
    simpa only [norm_neg,norm_one] using hk
  | succ j =>
    rw [pow_succ,Module.End.mul_apply,hd,map_zero]
    exact h0

theorem modelMonU (hK : 0 ≤ K)
    (hT : F.T = coord μ Ω s.T) (hY : F.Y = coord μ Ω s.Y)
    (hk : 1 ≤ K) (hc : ∀ i, Coeff s Ω (F.u i) K) :
    ∀ i, ModelMon s (u s F h hK i) := by
  intro i
  cases i with
  | inl i =>
    exact Coeff.model s h (p := u s F h hK (.inl i)) (minus_one s Ω hk) (by change (1:ℕ) ≤ 3; decide)
      (.inl (.inr (.inl rfl))) (.inr (.inl rfl)) (.inl (.inr (.inl rfl)))
  | inr i =>
    have ht := (F.fu i).2.1
    have hy := (F.fu i).2.2.1
    rw [hT] at ht
    rw [hY] at hy
    exact Coeff.model s h (p := u s F h hK (.inr i)) (hc i) (by change (0:ℕ) ≤ 3; decide)
      (.inr ⟨i,rfl⟩) (.inr (.inr (.inr ⟨i,rfl⟩)))
      (.inr ⟨rfl,fun x _ => congrArg (fun g : Coef X => g.val x) ht,
        fun x _ => congrArg (fun g : Coef X => g.val x) hy⟩)

theorem modelMonV (hL : 0 ≤ L)
    (hT : F.T = coord μ Ω s.T) (hY : F.Y = coord μ Ω s.Y)
    (hr : Coeff s Ω ((A:ℂ) • dc s.T φ) L)
    (hs : Coeff s Ω (-((A:ℂ) • dc s.S φ)) L)
    (hc : ∀ i, Coeff s Ω (F.β i) L) :
    ∀ i, ModelMon s (v s F h A φ hL i) := by
  intro i
  cases i with
  | inl i =>
    cases i with
    | false =>
      exact Coeff.model s h (p := v s F h A φ hL (.inl false)) hs (by change (0:ℕ) ≤ 3; decide) (.inl (.inl rfl)) (.inl rfl) (.inl (.inl rfl))
    | true =>
      exact Coeff.model s h (p := v s F h A φ hL (.inl true)) hr (by change (0:ℕ) ≤ 3; decide)
        (.inl (.inr (.inl rfl))) (.inr (.inl rfl)) (.inl (.inr (.inl rfl)))
  | inr i =>
    have ht := (F.fb i).2.1
    have hy := (F.fb i).2.2.1
    rw [hT] at ht
    rw [hY] at hy
    exact Coeff.model s h (p := v s F h A φ hL (.inr i)) (hc i) (by change (0:ℕ) ≤ 3; decide)
      (.inr ⟨i,rfl⟩) (.inr (.inr (.inr ⟨i,rfl⟩)))
      (.inr ⟨rfl,fun x _ => congrArg (fun g : Coef X => g.val x) ht,
        fun x _ => congrArg (fun g : Coef X => g.val x) hy⟩)

end
end OnePatch.Physical.AxialBlock
