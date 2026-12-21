import PhysicalBounds
import ActualWindow

namespace OnePatch.Concrete
open Set MeasureTheory Curvature Cutoff Residual
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] {μ : Measure X} {Ω Λ : Set X}

private theorem equal_diff (a b : Diff (mult μ Λ)) (hd : a.d = b.d) (ho : a.op = b.op) :
    a = b := by
  cases a
  cases b
  congr

theorem plus_dir (μ : Measure X) (Λ : Set X) (x y : X) :
    (coord μ Λ x).mix (coord μ Λ y) 1 1 = coord μ Λ (x+y) := by
  apply equal_diff
  · simp only [Diff.mix,one_smul]
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext p
    exact (map_add (fderiv ℝ a.val p) x y).symm
  · simp only [Diff.mix,one_smul]
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext p
    exact (map_add (fderiv ℝ a.val p) x y).symm

theorem minus_dir (μ : Measure X) (Λ : Set X) (x y : X) :
    (coord μ Λ x).mix (coord μ Λ y) 1 (-1) = coord μ Λ (x-y) := by
  apply equal_diff
  · simp only [Diff.mix,one_smul]
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext p
    change (fderiv ℝ a.val p) x + (-1:ℂ) * (fderiv ℝ a.val p) y = (fderiv ℝ a.val p) (x-y)
    rw [map_sub]
    ring
  · simp only [Diff.mix,one_smul]
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext p
    change (fderiv ℝ a.val p) x + (-1:ℂ) * (fderiv ℝ a.val p) y = (fderiv ℝ a.val p) (x-y)
    rw [map_sub]
    ring

def family (s : Form X ι) (P : X → Prop) : Prop :=
  P s.T ∧ ∀ i, P (s.U i) ∧ P (s.T + s.U i) ∧ P (s.T - s.U i)

omit [MeasurableSpace X] in
theorem family.imp {s : Form X ι} {P Q : X → Prop} (a : family s P) (f : ∀ x, P x → Q x) :
    family s Q :=
  ⟨f _ a.1, fun i => ⟨f _ (a.2 i).1, f _ (a.2 i).2.1, f _ (a.2 i).2.2⟩⟩

variable [BorelSpace X] [μ.IsAddHaarMeasure] [Fintype ι]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {K C C₀ h L A r d m lam N : ℝ} {Q χ φ : Coef X} {s : Form X ι} {k : Test μ Λ}

theorem from_windows (e : Ω ⊆ Λ) (hχ : tsupport χ.val ⊆ Ω)
    (ha : A = h*L) (hh : 0 < h) (hs : h ≤ r) (ht : h ≤ 1) (hd : 0 ≤ d) (hm : 0 ≤ m)
    (hp : Profile s Λ Q χ K) (hb : WeightBounds s Λ φ A C) (hc : Bounded s Λ C₀)
    (he : mult μ Λ χ ((spray s μ Λ).operator h k) = 0)
    (hN : 0 < N) (hlo : m * Real.exp (-lam*L) ≤ N)
    (hw : family s fun x => Nonempty (Window H (mult μ Λ Q) (coord μ Λ x)
      (mult μ Λ (weight L φ) k) 3 h r d (m * Real.exp (-5*lam*L))))
    (hy : Nonempty (Window H (mult μ Λ Q) (coord μ Λ s.T)
      (D (coord μ Λ s.Y) h (mult μ Λ (weight L φ) k)) 1 h r d (m * Real.exp (-5*lam*L)))) :
    ‖physical s μ Ω h A φ (localized φ χ hχ L k)‖ / N ≤
      h * factor ι C₀ K C r d * Real.exp (-4*lam*L) := by
  have data : Directions.Data (spray s μ Λ) H (mult μ Λ Q) (mult μ Λ (weight L φ) k)
      h r d (m * Real.exp (-5*lam*L)) := by
    refine ⟨fun i => compatible μ Λ s.T (s.U i), hw.1.some, hy.some,
      fun i => (hw.2 i).1.some, fun i => ?_, fun i => ?_⟩
    · simp only [spray,plus_dir]
      exact (hw.2 i).2.1.some
    · simp only [spray,minus_dir]
      exact (hw.2 i).2.2.some
  rw [norm_residual e hχ ha k]
  exact Directions.normalized (spray s μ Λ) data hh hs ht hd hm (supports hp)
    (physical_weight ha hb) (coeffs hc (weight L φ)) he hN hlo

end
end OnePatch.Concrete
