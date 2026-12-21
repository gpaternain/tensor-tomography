import KPolyDef

/-! Restriction of tensors to an affine slope chart. Only the slope space
needs to be finite-dimensional. No symmetry is assumed. -/
namespace OnePatch.Angular.Calculus.Realization
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k m : ℕ}

/-- Split off the first slot of the tensor, then expand the slope in a basis. -/
theorem SlopeDegree.tensor (a : Y) (L : E →L[ℝ] Y) (T : Y [×k]→L[ℝ] ℂ) :
    SlopeDegree k (fun z => T (fun _ => a + L z)) := by
  induction k with
  | zero =>
    have he : (fun z : E => T (fun _ => a + L z)) = (fun _ => T (fun _ => a)) := by
      funext z
      exact congrArg T (Subsingleton.elim _ _)
    rw [he]
    exact .const _ _
  | succ k ih =>
    let e := Module.finBasis ℝ E
    let ℓ := fun i => (e.coord i).toContinuousLinearMap
    have he (z : E) : ∑ i, ℓ i z • e i = z := e.sum_repr z
    let F := fun b : Y => fun z : E => T.curryLeft b (fun _ => a + L z)
    have low : SlopeDegree (k+1) (F a) :=
      (ih (T.curryLeft a)).mono (Nat.le_succ k)
    have high : SlopeDegree (k+1)
        (fun z : E => ∑ i, (ℓ i z : ℂ) * F (L (e i)) z) :=
      SlopeDegree.sum Finset.univ (fun i z => (ℓ i z : ℂ) * F (L (e i)) z)
        (fun i _ => .linear (ℓ i) (ih (T.curryLeft (L (e i)))))
    have split (z : E) : T (fun _ => a + L z) =
        F a z + ∑ i, (ℓ i z : ℂ) * F (L (e i)) z := by
      have h : T (fun _ => a + L z) = T.curryLeft (a + L z) (fun _ => a + L z) := by
        rw [ContinuousMultilinearMap.curryLeft_apply]
        exact congrArg T (Fin.cons_self_tail (fun _ : Fin (k+1) => a + L z)).symm
      have hL : L z = ∑ i, ℓ i z • L (e i) := by
        simpa only [map_sum,map_smul] using (congrArg L (he z)).symm
      rw [h]
      conv_lhs => arg 1; rw [hL]
      simp only [map_add,map_sum,map_smul,ContinuousMultilinearMap.add_apply,
        ContinuousMultilinearMap.sum_apply,ContinuousMultilinearMap.smul_apply,Complex.real_smul,F]
    rw [funext split]
    exact low.add high

variable {v : ℝ × E → E → ℂ} {y : ℝ × E} {q : E}

/-- Source and endpoint tensors can have distinct ranks bounded by m. -/
theorem PolynomialSlope.tensor (hk : k ≤ m) (a : Y) (L : E →L[ℝ] Y)
    (T : Y [×k]→L[ℝ] ℂ) (h : ∀ᶠ z in 𝓝 q, v y z = T (fun _ => a + L z)) :
    PolynomialSlope m v y q :=
  ⟨_, (SlopeDegree.tensor a L T).mono hk, h⟩

theorem PolynomialSlope.real_tensor (hk : k ≤ m) (a : Y) (L : E →L[ℝ] Y)
    (T : Y [×k]→L[ℝ] ℝ) (h : ∀ᶠ z in 𝓝 q, v y z = (T (fun _ => a + L z) : ℂ)) :
    PolynomialSlope m v y q :=
  PolynomialSlope.tensor hk a L (Complex.ofRealCLM.compContinuousMultilinearMap T) h

end
end OnePatch.Angular.Calculus.Realization
