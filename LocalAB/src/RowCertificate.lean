import RowGaussian
import RowBudget
import Upper

/-!
The transverse and Z budgets for a physical cell. Only the term for
the Z commutator uses B/δ. The constant used for the matrix estimate
can be taken independent of the Gaussian width.
-/
namespace OnePatch.Physical
open MeasureTheory Curvature Model Perturbation Concrete Transverse
noncomputable section

variable {X ι κ ξ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure] {Ω : Set X} [DecidableEq ι]
    {a : Coordinates ι (mult μ Ω)} {h q A A₀ δ τ η B K C e : ℝ}
    {s : Form X ι} {W φ₀ : Coef X} {w : Test μ Ω} {β : ι → X}
    {z : κ → Mon μ Ω s h} {y : ξ → Mon μ Ω s h} {d : ι → κ → ℝ}

omit [FiniteDimensional ℝ X] in
theorem cr_concrete (hu : ∀ i, a.U i = coord μ Ω (s.U i))
    (hv : ∀ i, a.V i = coord μ Ω (β i)) (h A : ℝ) (W : Coef X) (k : ι) :
    a.D h A W k = Concrete.crOp s β μ Ω h A W k := by
  rw [Coordinates.D,Diff.weighted,Coordinates.bar,hu,hv]
  unfold Concrete.crOp Cutoff.CR.op
  rw [map_smul]
  rfl

theorem matrix_price (n : ℕ) (hh : 0 < h) (ha : 0 < A) (hA : A ≤ A₀)
    (ht : 0 ≤ τ) (hb : 0 ≤ B)
    (hm : 1 + (n:ℝ) * (A₀ * (A₀ * τ * B)) ≤ C) :
    h/A + n*(h*(A*τ*B)) ≤ C*(h/A) := by
  have h₀ := ha.trans_le hA
  have ha₂ := mul_le_mul hA hA ha.le h₀.le
  have hx : A * (A*τ*B) ≤ A₀ * (A₀*τ*B) := by
    simp only [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha₂ ht) hb
  calc
    _ = (1 + n * (A * (A*τ*B))) * (h/A) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((add_le_add_left
      (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) n)) 1).trans hm) (by positivity)

variable [Fintype ι]

structure RowResult [Fintype κ] [Fintype ξ] (a : Coordinates ι (mult μ Ω)) (s : Form X ι)
    (z : κ → Mon μ Ω s h) (y : ξ → Mon μ Ω s h)
    (W φ₀ : Coef X) (w : Test μ Ω) (d : ι → κ → ℝ) (q δ B τ A e C : ℝ) : Prop where
  cr : size (fun j => a.D h A W j w) ≤ C * (h/A)
  mixed : size (fun p : ι × ι => (rowDir μ Ω h (s.Z p.2)).op (a.D h A W p.1 w)) +
    (Fintype.card ι : ℝ) * (h * (A * τ * B)) ≤ C * (h/A)
  rows : CRRows a (rowDir μ Ω h s.S) (fun j => rowDir μ Ω h (s.Z j)) z
    (smallPart a A φ₀) (gaussPart a q δ A) w (A*τ) B d
  rowBudget : (∑ k, rowPrice (Fintype.card ι) z (A * τ) B (d k) ^ 2) ≤
    (e + C * (h/A))^2
  zBudget : Fintype.card ι * (mass y (B/δ))^2 ≤ C^2

theorem matrix_from_upper (hh : 0 < h) (ha : 0 < A) (hA : A ≤ A₀)
    (hw : Upper s β w W h A δ B 1 1)
    (hu : ∀ i, a.U i = coord μ Ω (s.U i))
    (hv : ∀ i, a.V i = coord μ Ω (β i))
    (ht : 0 ≤ τ) (hm : 1 + Fintype.card ι * (A₀ * (A₀ * τ * B)) ≤ C) :
    size (fun j => a.D h A W j w) ≤ C * (h/A) ∧
    size (fun p : ι × ι => (rowDir μ Ω h (s.Z p.2)).op (a.D h A W p.1 w)) +
      (Fintype.card ι : ℝ) * (h * (A * τ * B)) ≤ C * (h/A) := by
  have hb := (norm_nonneg w).trans hw.jets.base.base
  have hc := hw.cr
  rw [crError, one_mul] at hc
  simp only [pow_zero,Module.End.one_apply, ← cr_concrete hu hv] at hc
  let p := size (fun j => a.D h A W j w)
  let r := size (fun p : ι × ι => (rowDir μ Ω h (s.Z p.2)).op (a.D h A W p.1 w))
  change p + r ≤ h/A at hc
  have hp : 0 ≤ p := size_nonneg _
  have hr : 0 ≤ r := size_nonneg _
  have hm' := matrix_price (Fintype.card ι) hh ha hA ht hb hm
  have ht' : (0:ℝ) ≤ Fintype.card ι * (h * (A * τ * B)) := by positivity
  change p ≤ _ ∧ r + _ ≤ _
  constructor <;> linarith only [hc,hp,hr,hm',ht']

variable [Fintype κ] [Fintype ξ]

set_option maxHeartbeats 900000 in
theorem row_result (hh : 0 < h) (ha : 0 < A) (hA : A ≤ A₀)
    (hδ : 0 < δ) (hw : Upper s β w W h A δ B 1 1)
    (hu : ∀ i, a.U i = coord μ Ω (s.U i))
    (hv : ∀ i, a.V i = coord μ Ω (β i))
    (hf : ∀ k, Frozen (coord μ Ω s.S) (coord μ Ω s.T) (coord μ Ω s.Y)
      (fun i => coord μ Ω (s.Z i)) (a.β k))
    (hz : ∀ i, SmoothMon s (z i))
    (hl : ∀ i, light s h (z i).X.op)
    (hc : ∀ j, sizeOn Ω (a.Bstar j) 1)
    (hd : ∀ k i, 0 ≤ d k i)
    (hb : ∀ k i, sizeOn Ω ((a.bar k).d (z i).a) (d k i))
    (hr : RowPhase a s φ₀ τ)
    (hK : 0 ≤ K)
    (hkz : ∀ i, (z i).c ≤ K) (hky : ∀ i, (y i).c ≤ K)
    (hη : 0 ≤ η) (hd' : ∀ k i, d k i ≤ A*τ+η+h)
    (he : rowFactor (Fintype.card ι) (Fintype.card κ) K B * (A₀*τ+η) ≤ e)
    (hC : rowFactor (Fintype.card ι) (Fintype.card κ) K B * A₀ ≤ C)
    (hm : 1 + Fintype.card ι * (A₀ * (A₀ * τ * B)) ≤ C)
    (hy : (Fintype.card ι:ℝ) * (Fintype.card ξ * (K*(B/δ))) ≤ C) :
    RowResult a s z y W φ₀ w d q δ B τ A e C := by
  obtain ⟨cr,mx⟩ := matrix_from_upper hh ha hA hw hu hv hr.pos hm
  have hp := gauss_bounds a q δ φ₀ ha.le hu hf hz hc hd hb hr
  have hB := (norm_nonneg w).trans hw.jets.base.base
  exact ⟨cr,mx,rows_from_samples β hu hv hz hl hp hw.jets,
    row_budget (fun i => (hz i).order) hkz hp.pos le_rfl hd' hd hB hK hh.le ha hA hr.pos hη he hC,
    z_budget _ hky (by positivity) hy⟩

end
end OnePatch.Physical
