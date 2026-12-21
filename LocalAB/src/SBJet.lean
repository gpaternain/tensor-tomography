import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Jet identities for the boundary argument. Symmetry is derived from
the real Hessian theorem, so no analyticity assumption is needed. -/
namespace OnePatch.Physical.Geometry.Contour.BoundaryJet
open Filter Function Set Topology
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6400

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {U : D → ℝ} {X : D → D} {z : D} {n : ℕ}

private theorem smooth_jet (hu : ContDiffAt ℝ ∞ U z) (k : ℕ) :
    ContDiffAt ℝ ∞ (iteratedFDeriv ℝ k U) z :=
  hu.iteratedFDeriv_right (by norm_cast)

private theorem hessian (hu : ContDiffAt ℝ ∞ U z) (m : Fin (n+2) → D) :
    iteratedFDeriv ℝ (n+2) U z m =
    fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ n U)) z (m 0) (m (Fin.succ 0))
      (Fin.tail (Fin.tail m)) := by
  let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => D) ℝ).symm
  have hd := ((smooth_jet hu n).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have e := (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  rw [iteratedFDeriv_succ_apply_left,iteratedFDeriv_succ_eq_comp_left,e]
  rfl

private theorem first_two (hu : ContDiffAt ℝ ∞ U z) (m p : Fin (n+2) → D)
    (h₁ : m 0 = p (Fin.succ 0)) (h₂ : m (Fin.succ 0) = p 0)
    (ht : Fin.tail (Fin.tail m) = Fin.tail (Fin.tail p)) :
    iteratedFDeriv ℝ (n+2) U z m = iteratedFDeriv ℝ (n+2) U z p := by
  have he := (smooth_jet hu n).isSymmSndFDerivAt (by simp; norm_cast)
  rw [hessian hu m,hessian hu p,h₁,h₂,ht,he]

private theorem same_head (hu : ContDiffAt ℝ ∞ U z) (m p : Fin (n+1) → D)
    (h₁ : m 0 = p 0)
    (ht : ∀ᶠ y in 𝓝 z, iteratedFDeriv ℝ n U y (Fin.tail m) =
      iteratedFDeriv ℝ n U y (Fin.tail p)) :
    iteratedFDeriv ℝ (n+1) U z m = iteratedFDeriv ℝ (n+1) U z p := by
  have he : (fun y => iteratedFDeriv ℝ n U y (Fin.tail m)) =ᶠ[𝓝 z]
      (fun y => iteratedFDeriv ℝ n U y (Fin.tail p)) := ht
  have hd := (smooth_jet hu n).differentiableAt (by simp)
  simp only [iteratedFDeriv_succ_apply_left,h₁]
  rw [← fderiv_continuousMultilinear_apply_const_apply hd,he.fderiv_eq,
    fderiv_continuousMultilinear_apply_const_apply hd]

private theorem cycle (hu : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ U y) (m : Fin n → D) (a : D) :
    iteratedFDeriv ℝ (n+1) U z (Fin.snoc m a) =
    iteratedFDeriv ℝ (n+1) U z (Fin.cons a m) := by
  induction n generalizing z with
  | zero => simp [Fin.snoc_zero]
  | succ n ih =>
    induction m using Fin.consCases with
    | h b m =>
      rw [← Fin.cons_snoc_eq_snoc_cons]
      trans iteratedFDeriv ℝ (n+2) U z (Fin.cons b (Fin.cons a m))
      · apply same_head hu.self_of_nhds _ _ (by simp)
        filter_upwards [hu.eventually_nhds] with y hy
        simpa only [Fin.tail_cons] using ih hy m
      · exact first_two hu.self_of_nhds _ _ (by simp) (by simp) (by simp)


private theorem first_swap (hu : ContDiffAt ℝ ∞ U z) (m : Fin (n+2) → D) :
    iteratedFDeriv ℝ (n+2) U z m =
    iteratedFDeriv ℝ (n+2) U z (m ∘ Equiv.swap 0 (Fin.succ 0)) := by
  apply first_two hu _ _ (by simp) (by simp)
  funext i
  change m i.succ.succ = m (Equiv.swap 0 (Fin.succ 0) i.succ.succ)
  rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
    ((Fin.succ_injective _).ne (Fin.succ_ne_zero i))]

theorem jet_swap (hu : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ U y)
    (m : Fin (n+1) → D) (i : Fin (n+1)) :
    iteratedFDeriv ℝ (n+1) U z m = iteratedFDeriv ℝ (n+1) U z (m ∘ Equiv.swap 0 i) := by
  induction n generalizing z with
  | zero =>
    rw [show i = 0 by omega]
    simp
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      let e := Equiv.swap (0 : Fin (n+2)) (Fin.succ 0)
      let p := Equiv.swap (Fin.succ 0) j.succ
      by_cases hj : j = 0
      · subst j
        exact first_swap hu.self_of_nhds m
      have ht : iteratedFDeriv ℝ (n+2) U z (m ∘ e) =
          iteratedFDeriv ℝ (n+2) U z (m ∘ e ∘ p) := by
        apply same_head hu.self_of_nhds _ _ (by
          simp [p,Equiv.swap_apply_def,Ne.symm (Fin.succ_ne_zero j)])
        have htail : Fin.tail (m ∘ e ∘ p) = Fin.tail (m ∘ e) ∘ Equiv.swap 0 j := by
          funext k
          simp only [p,Fin.tail,comp_apply,(Fin.succ_injective _).swap_apply]
        rw [htail]
        filter_upwards [hu.eventually_nhds] with y hy
        exact ih hy _ _
      have hp : (m ∘ e ∘ p) ∘ e = m ∘ Equiv.swap 0 j.succ := by
        funext k
        change m (e (Equiv.swap (Fin.succ 0) j.succ (e k))) = m _
        rw [← e.injective.swap_apply,show e (Fin.succ 0) = 0 from Equiv.swap_apply_right _ _,
          show e j.succ = j.succ from Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) ((Fin.succ_injective _).ne hj)]
        simp [e]
      exact (first_swap hu.self_of_nhds m).trans (ht.trans
        ((first_swap hu.self_of_nhds _).trans (congrArg _ hp)))

/-- Freezing the field at the center changes the transport by the
pairing of a first-order remainder with a covector vanishing to order n. -/
private theorem freeze (hu : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ U y)
    (hx : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ X y)
    (hz : ∀ j, j ≤ n → iteratedFDeriv ℝ j U z = 0) :
    iteratedFDeriv ℝ n (fun y => fderiv ℝ U y (X y - X z)) z = 0 := by
  obtain ⟨s,hsub,ho,hmem⟩ := mem_nhds_iff.mp (hu.and hx)
  have hf : ContDiffOn ℝ ∞ (fderiv ℝ U) s :=
    fun _ h => ((hsub h).1.fderiv_right (m := ∞) (by simp)).contDiffWithinAt
  have hg : ContDiffOn ℝ ∞ (fun y => X y - X z) s :=
    fun _ h => ((hsub h).2.sub contDiffAt_const).contDiffWithinAt
  let B := ContinuousLinearMap.id ℝ (D →L[ℝ] ℝ)
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear hf hg ho.uniqueDiffOn hmem
    (n := n) (by norm_cast; exact le_top)
  have he : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : D → F) (j : ℕ),
      iteratedFDerivWithin ℝ j f s z = iteratedFDeriv ℝ j f z :=
    fun _ _ => iteratedFDerivWithin_of_isOpen _ ho hmem
  simp only [he] at h
  refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
  refine h.trans ?_
  rw [Finset.sum_eq_zero, mul_zero]
  intro i hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rcases hi'.eq_or_lt with rfl | hi''
  · rw [Nat.sub_self,norm_iteratedFDeriv_zero,sub_self,norm_zero,mul_zero]
  rw [norm_iteratedFDeriv_fderiv,hz _ (Nat.succ_le_of_lt hi'')]
  simp

theorem transport_jet (hu : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ U y)
    (hx : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ X y)
    (hz : ∀ j, j ≤ n → iteratedFDeriv ℝ j U z = 0) (m : Fin n → D) :
    iteratedFDeriv ℝ n (fun y => fderiv ℝ U y (X y)) z m =
    fderiv ℝ (iteratedFDeriv ℝ n U) z (X z) m := by
  let A := ContinuousLinearMap.apply ℝ ℝ (X z)
  have hd := hu.self_of_nhds.fderiv_right (m := ∞) (by simp)
  have hr := hd.clm_apply (hx.self_of_nhds.sub (contDiffAt_const (c := X z)))
  have hs := hd.continuousLinearMap_comp A
  have hn : (n : WithTop ℕ∞) ≤ ∞ := by norm_cast; exact le_top
  have he : (fun y => fderiv ℝ U y (X y)) =
      (fun y => fderiv ℝ U y (X y - X z)) + A ∘ fderiv ℝ U := by
    funext y
    simp [A]
  rw [he,iteratedFDeriv_add_apply (hr.of_le hn) (hs.of_le hn),freeze hu hx hz,
    zero_add,A.iteratedFDeriv_comp_left hd hn]
  have ec := cycle hu m (X z)
  rw [iteratedFDeriv_succ_apply_right,Fin.init_snoc,Fin.snoc_last,
    iteratedFDeriv_succ_apply_left,Fin.cons_zero,Fin.tail_cons] at ec
  exact ec

end
end OnePatch.Physical.Geometry.Contour.BoundaryJet
