import SymmetricSplit

/-! The separated adjoint has no transverse momentum in its remainder.
The three non-constant principal coefficients are the scalar correction
and the two first derivatives of the phase. The radial and Y derivatives
of the reference phase cancel in the sum. -/
namespace OnePatch.Physical.Normal
open Concrete MeasureTheory Curvature Complex Perturbation
open scoped ComplexConjugate
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [BorelSpace X] [FiniteDimensional ℝ X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {Ω : Set X} (s : Form X ι) (F : Model.Frame ι (mult μ Ω)) (h A : ℝ)
  (φ₀ φ : Coef X)

omit [FiniteDimensional ℝ X] in
theorem minus_block {κ : Type*} [Fintype κ] (z : κ → Term (coord μ Ω s.T) h)
    (c d e : Dual z → ℝ) :
    minus (block (fSpray z c)) (block (gSpray z d)) = block (adjFamily z e) := by
  have h₀ (b : Dual z → ℝ) : block (adjFamily z b) = block (adjFamily z e) := by
    rw [block,block,Fintype.sum_sigma,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    exact (adj_expand (z i) (fun j => b ⟨i,j⟩)).trans (adj_expand (z i) (fun j => e ⟨i,j⟩)).symm
  rw [minus,fSpray,gSpray,pair_block,pair_block,h₀ c,h₀ d]
  simp only [map_div₀,map_one,map_ofNat,map_neg,conj_I]
  match_scalars <;> ring_nf <;> rw [I_sq] <;> ring

variable [Fintype ι]

def scalarStar :=
  aReal s F A φ - I • aImag s F h A 0 φ

def zBase (m : Bool × Bool → ℝ) : Bool × Bool → Term (coord μ Ω s.T) h
  | (true,true) => mono h s.T (some s.Y) 1 (-1) (m (true,true))
  | (true,false) => mono h s.T none 0 (scalarStar s F h A φ) (m (true,false))
  | (false,true) => mono h s.T (some s.Y) 0 (shift A φ s.T) (m (false,true))
  | (false,false) => mono h s.T none 1 (shift A φ s.Y) (m (false,false))

def z (m : Bool × Bool → ℝ) (r : DualTail (μ := μ) (Ω := Ω) s h A φ → ℝ) :=
  Sum.elim (zBase s F h A φ m) (adjFamily (remainder s h A φ) r)

theorem z_eq (m : Bool × Bool → ℝ) (r : DualTail (μ := μ) (Ω := Ω) s h A φ → ℝ) :
    block (z s F h A φ m r) =
      block (zBase s F h A φ m) + block (adjFamily (remainder s h A φ) r) := by
  simp only [z,block,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem zBase_eq (m : Bool × Bool → ℝ) :
    let M := mult μ Ω
    let D := fun x => Model.D (coord μ Ω x) h
    block (zBase s F h A φ m) = -(D s.T * D s.Y) + M (scalarStar s F h A φ) +
      (M (shift A φ s.T) * D s.Y + M (shift A φ s.Y) * D s.T) := by
  dsimp only
  simp only [block,Fintype.sum_prod_type,Fintype.sum_bool,zBase,mono,axis,
    Term.op,Term.bare,unitDir,Perturbation.momentum,map_neg,map_one,neg_mul,
    pow_one,pow_zero,one_mul,mul_one]
  have hh : Commute (Model.D (coord μ Ω s.Y) h) (Model.D (coord μ Ω s.T) h) :=
    commute_D μ Ω s.Y s.T h
  rw [hh.eq]

variable [DecidableEq ι] (a : Coordinates ι (mult μ Ω))
  (Z : ι → Direction (mult μ Ω) h)

omit [FiniteDimensional ℝ X] in
theorem zPart_eq (he : Matches s F)
    (hu : ∀ j, a.u j = F.u j) (hb : ∀ j, a.β j = F.β j)
    (hz : ∀ j, (Z j).op = Model.D (F.Z j) h) :
    zPart a Z =
      (∑ j, mult μ Ω (F.u j) * Model.D (coord μ Ω (s.Z j)) h) -
      I • (∑ j, mult μ Ω (F.β j) * Model.D (coord μ Ω (s.Z j)) h) := by
  simp only [zPart,Coordinates.Bstar,hu,hb,hz,he.Z,map_sub,map_smul,sub_mul,
    smul_mul_assoc,Finset.sum_sub_distrib,Finset.smul_sum]

set_option maxHeartbeats 1000000 in
theorem modelStar (he : Matches s F) (m : Bool × Bool → ℝ)
    (hu : ∀ j, a.u j = F.u j) (hb : ∀ j, a.β j = F.β j)
    (hz : ∀ j, (Z j).op = Model.D (F.Z j) h) :
    minus (F.U h + mult μ Ω (aReal s F A φ)) (F.V h A φ₀ + gOp s F h A φ₀ φ) =
      Model.D (coord μ Ω s.S) h + block (zBase s F h A φ m) + zPart a Z := by
  rw [minus,zBase_eq,zPart_eq s F h a Z he hu hb hz]
  have h₀ : F.V h A φ₀ + gOp s F h A φ₀ φ = F.V h A 0 + gOp s F h A 0 φ := by
    rw [imag_weight_eq s F h A φ₀ φ he,imag_weight_eq s F h A 0 φ he]
  rw [h₀]
  simp only [Model.Frame.U,Model.Frame.V,he.S,he.T,he.Y,he.Z,scalarStar,gOp,
    shift,map_zero,map_sub,map_smul,zero_mul,sub_zero,smul_zero,zero_add,smul_mul_assoc]
  simp only [smul_add,smul_smul,neg_mul,neg_smul]
  module

theorem normalPs (he : Matches s F) (b : ℝ) (d : Unit ⊕ Bool → ℝ)
    (c e : DualTail (μ := μ) (Ω := Ω) s h A φ → ℝ)
    (m : Bool × Bool → ℝ) (r : DualTail (μ := μ) (Ω := Ω) s h A φ → ℝ)
    (hu : ∀ j, a.u j = F.u j) (hb : ∀ j, a.β j = F.β j)
    (hz : ∀ j, (Z j).op = Model.D (F.Z j) h) :
    minus (F.U h + block (f s F h A φ b c)) (F.V h A φ₀ + block (g s F h A φ₀ φ d e)) =
      Model.D (coord μ Ω s.S) h + block (z s F h A φ m r) + zPart a Z := by
  rw [f_eq,g_eq,z_eq]
  have ht := minus_block s h (remainder (μ := μ) (Ω := Ω) s h A φ) c e r
  rw [← ht]
  have hm := modelStar s F h A φ₀ φ a Z he m hu hb hz
  simp only [minus,smul_add] at hm ⊢
  rw [← sub_eq_zero]
  have hh := sub_eq_zero.mpr hm
  clear hm
  rw [show (0 : Op (Test μ Ω)) = _ from hh.symm]
  abel

end
end OnePatch.Physical.Normal
