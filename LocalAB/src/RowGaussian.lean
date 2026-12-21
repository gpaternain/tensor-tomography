import RowsFromSamples

/-!
Separate the Gaussian using its exact coefficient. All derivatives of
the remaining part needed for the rows are taken before scaling by A.
-/
namespace OnePatch.Physical
open MeasureTheory Curvature Model Perturbation Concrete Complex
noncomputable section
set_option synthInstance.maxHeartbeats 80000

variable {X ι κ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {Ω : Set X} {h A τ : ℝ} {s : Form X ι} {z : κ → Mon μ Ω s h} {d : ι → κ → ℝ}
    [DecidableEq ι]

def smallPart (a : Coordinates ι (mult μ Ω)) (A : ℝ) (φ₀ : Coef X) (k : ι) :=
  (A:ℂ) • (a.bar k).d φ₀

def gaussPart (a : Coordinates ι (mult μ Ω)) (q δ A : ℝ) (k : ι) :=
  ((A:ℂ) * ((q:ℂ)/((δ:ℂ)*(A:ℂ))^2) * I) • a.β k

omit [BorelSpace X] [μ.IsAddHaarMeasure] in
theorem bar_beta_sq [Fintype ι] (a : Coordinates ι (mult μ Ω)) (k : ι) :
    (a.bar k).d a.betaSq = I • a.β k := by
  have aux (i : ι) : (a.bar k).d (a.β i ^ 2) = if k=i then I • a.β i else 0 := by
    rw [sq, (a.bar k).product]
    simp only [Coordinates.bar, Diff.mix, LinearMap.add_apply, LinearMap.smul_apply,
      a.ub,a.db,smul_zero,zero_add,smul_mul_assoc,mul_smul_comm]
    by_cases he : k = i
    · simp only [if_pos he,one_mul,mul_one]
      module
    · simp [he]
  simp [Coordinates.betaSq, map_sum, aux]

omit [BorelSpace X] [μ.IsAddHaarMeasure] in
theorem gauss_split [Fintype ι] (a : Coordinates ι (mult μ Ω)) (q δ A : ℝ) (φ₀ : Coef X)
    (k : ι) :
    (A:ℂ) • (a.bar k).d (a.weight q δ A φ₀) =
      smallPart a A φ₀ k + gaussPart a q δ A k := by
  rw [Coordinates.weight,map_add,map_smul,bar_beta_sq,smul_add,smul_smul,smul_smul]
  simp only [smallPart,gaussPart,mul_assoc]

/-- The unscaled, non-Gaussian derivatives of the phase controlled on Ω. -/
structure RowPhase (a : Coordinates ι (mult μ Ω)) (s : Form X ι) (φ₀ : Coef X) (τ : ℝ) :
    Prop where
  pos : 0 ≤ τ
  along : ∀ k, sizeOn Ω (dc s.S ((a.bar k).d φ₀)) τ
  base : ∀ k, ∀ r ≤ 3, sizeOn Ω ((dc s.T ^ r) ((a.bar k).d φ₀)) τ
  Y : ∀ k, ∀ r ≤ 3, sizeOn Ω ((dc s.T ^ r) (dc s.Y ((a.bar k).d φ₀))) τ
  U : ∀ k i, ∀ r ≤ 3, sizeOn Ω ((dc s.T ^ r) (dc (s.U i) ((a.bar k).d φ₀))) τ
  Z : ∀ k i, ∀ r ≤ 3, sizeOn Ω ((dc s.T ^ r) (dc (s.Z i) ((a.bar k).d φ₀))) τ

omit [MeasurableSpace X] [BorelSpace X] in
theorem scaled_size {f : Coef X} (ha : 0 ≤ A) (hb : sizeOn Ω f τ) :
    sizeOn Ω ((A:ℂ) • f) (A*τ) := by
  intro x hx
  change ‖(A:ℂ) * f.val x‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left (hb x hx) ha

theorem RowPhase.axis {a : Coordinates ι (mult μ Ω)} {φ₀ : Coef X} {p : Mon μ Ω s h}
    (hr : RowPhase a s φ₀ τ) (hp : SmoothMon s p) (k : ι) (r : ℕ) (hh : r ≤ p.n) :
    sizeOn Ω ((dc s.T ^ r) (p.X.d ((a.bar k).d φ₀))) τ := by
  rcases hp.axis with h'|h'|⟨i,h'⟩|⟨i,h'⟩
  · rw [h', LinearMap.zero_apply,map_zero]
    intro x _
    change ‖(0:ℂ)‖ ≤ τ
    exact (norm_zero.trans_le hr.pos)
  · rw [h']; exact hr.Y k r (hh.trans hp.order)
  · rw [h']; exact hr.U k i r (hh.trans hp.order)
  · rw [h']; exact hr.Z k i r (hh.trans hp.order)

set_option maxHeartbeats 600000 in
theorem gauss_bounds [FiniteDimensional ℝ X] (a : Coordinates ι (mult μ Ω))
    (q δ : ℝ) (φ₀ : Coef X) (hA : 0 ≤ A)
    (hu : ∀ i, a.U i = coord μ Ω (s.U i))
    (hf : ∀ k, Frozen (coord μ Ω s.S) (coord μ Ω s.T) (coord μ Ω s.Y)
      (fun i => coord μ Ω (s.Z i)) (a.β k))
    (hp : ∀ i, SmoothMon s (z i))
    (hc : ∀ j, sizeOn Ω (a.Bstar j) 1)
    (hd : ∀ k i, 0 ≤ d k i)
    (hb : ∀ k i, sizeOn Ω ((a.bar k).d (z i).a) (d k i))
    (hr : RowPhase a s φ₀ τ) :
    RowBounds a (rowDir μ Ω h s.S) (fun j => rowDir μ Ω h (s.Z j)) z
      (smallPart a A φ₀) (gaussPart a q δ A) (A*τ) d := by
  have he (k i) : (z i).X.d (a.β k) = 0 := by
    rcases (hp i).axis with h'|h'|⟨j,h'⟩|⟨j,h'⟩
    · rw [h']; rfl
    · rw [h']; exact (hf k).2.2.1
    · rw [h']; have e := a.ub j k; rw [hu] at e; exact e
    · rw [h']; exact (hf k).2.2.2 j
  have hg (k) (Y : Module.End ℂ (Coef X)) (hy : Y (a.β k) = 0) :
      vanishesOn Ω (Y (gaussPart a q δ A k)) := by
    rw [gaussPart,map_smul,hy,smul_zero]
    exact fun _ _ => rfl
  refine ⟨mul_nonneg hA hr.pos,?_,?_,hc,
    fun k => hg k _ (hf k).1,fun k j => hg k _ ((hf k).2.2.2 j),
    fun k => hg k _ (hf k).2.1,fun k i => hg k _ (he k i),?_,?_,?_,hd,hb⟩
  · intro k
    rw [smallPart,map_smul]
    exact scaled_size hA (hr.along k)
  · intro k j
    rw [smallPart,map_smul]
    apply scaled_size hA
    simpa only [pow_zero, Module.End.one_apply] using hr.Z k j 0 (by decide)
  · intro k i r hj
    rw [smallPart,map_smul]
    exact scaled_size hA (hr.base k r (hj.trans (hp i).order))
  · intro k i r hj
    rw [smallPart,map_smul,map_smul]
    exact scaled_size hA (hr.axis (hp i) k r hj)
  · intro i
    simpa only [pow_zero, Module.End.one_apply] using (hp i).radial 0 (by decide)

end
end OnePatch.Physical
