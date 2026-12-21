import PhysicalResidual

namespace OnePatch.Concrete
open MeasureTheory Curvature Cutoff Transverse
noncomputable section
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {Ω Λ : Set X} {s : Form X ι} {h A L K δ B : ℝ} {φ χ P : Coef X} {n : ℕ}

def bar (μ : Measure X) (Ω : Set X) (x y : X) : Diff (mult μ Ω) :=
  (coord μ Ω x).mix (coord μ Ω y) (1/2) (Complex.I/2)

def barCoef (x y : X) (φ : Coef X) :=
  (1/2:ℂ) • dc x φ + (Complex.I/2) • dc y φ

structure CRProfile (s : Form X ι) (β : ι → X) (Λ : Set X) (P χ : Coef X)
    (n : ℕ) (K : ℝ) : Prop where
  radial : ∀ j, ∀ i ≤ n, ∀ x ∈ Λ,
    ‖((dc s.T ^ i) (barCoef (s.U j) (β j) χ)).val x‖ ≤ K * ‖P.val x‖
  mixed : ∀ j i, ∀ x ∈ Λ,
    ‖(dc (s.Z i) (barCoef (s.U j) (β j) χ)).val x‖ ≤ K * ‖P.val x‖

def crOp (s : Form X ι) (β : ι → X) (μ : Measure X) [μ.IsAddHaarMeasure]
    (Λ : Set X) (h A : ℝ) (φ : Coef X) (j : ι) : Op (Test μ Λ) :=
  CR.op (M := mult μ Λ) (bar μ Λ (s.U j) (β j)) h ((A:ℂ) • barCoef (s.U j) (β j) φ)

def crError (s : Form X ι) (β : ι → X) (h A : ℝ) (φ : Coef X) (n : ℕ) (w : Test μ Ω) :=
  size (fun j => (D (coord μ Ω s.T) h ^ n) (crOp s β μ Ω h A φ j w)) +
  size (fun p : ι × ι => D (coord μ Ω (s.Z p.2)) h (crOp s β μ Ω h A φ p.1 w))

def crConstant (ι : Type*) [Fintype ι] (n : ℕ) (K δ : ℝ) :=
  (Real.sqrt (Fintype.card ι) * 2^n + 2 * (Fintype.card ι : ℝ)) * (K/δ)

theorem cr_extend (β : ι → X) (e : Ω ⊆ Λ) (w : Test μ Ω) :
    crError s β h A φ n w = crError s β h A φ n (extend μ e w) := by
  have hd (x : X) (m : ℕ) (u : Test μ Ω) :
      extend μ e ((D (coord μ Ω x) h ^ m) u) =
        (D (coord μ Λ x) h ^ m) (extend μ e u) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,← ih]
      rfl
  have hc (i : ι) : extend μ e (crOp s β μ Ω h A φ i w) =
      crOp s β μ Λ h A φ i (extend μ e w) := rfl
  have hd' (x : X) (u : Test μ Ω) :
      extend μ e (D (coord μ Ω x) h u) = D (coord μ Λ x) h (extend μ e u) := rfl
  unfold crError size
  simp only [← hc,← hd,← hd',(extend μ e).norm_map]

set_option maxHeartbeats 800000 in
theorem cr_local (β : ι → X) (v : Test μ Λ)
    (he : ∀ j, mult μ Λ χ (crOp s β μ Λ h A φ j v) = 0)
    (hp : CRProfile s β Λ P χ n (K/(δ*A)))
    (hh : 0 < h) (ht : h ≤ 1) (hk : 0 ≤ K) (hb : 0 ≤ B)
    (ha : 0 < A) (hδ : 0 < δ)
    (hv : Control (mult μ Λ P) (coord μ Λ s.T) h v n B)
    (hz : ∀ i, ‖mult μ Λ P (D (coord μ Λ (s.Z i)) h v)‖ ≤ B) :
    crError s β h A φ n (mult μ Λ χ v) ≤ crConstant ι n K δ * (h/A) * B := by
  exact CR.scaled (M := mult μ Λ) (Q := mult μ Λ P) (T := coord μ Λ s.T) (v := v)
    (k := K) (δ := δ) (A := A) (n := n) (fun j => bar μ Λ (s.U j) (β j)) (fun i => coord μ Λ (s.Z i))
    (fun j => (A:ℂ) • barCoef (s.U j) (β j) φ) he
    (fun j i hi => relative_estimate (hp.radial j i hi))
    (fun j i => relative_estimate (hp.mixed j i)) hh.le ht hk hb ha hδ hv hz

end
end OnePatch.Concrete
