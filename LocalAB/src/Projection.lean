import Fibre
namespace OnePatch.Projection
open Boundary Geometry Set
open scoped ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem finite [FiniteDimensional ℝ E] (j : ℕ)
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    FiniteDimensional ℝ (E [×j]→L[ℝ] F) := by
  induction j generalizing F with
  | zero => exact (continuousMultilinearCurryFin0 ℝ E F).symm.toLinearEquiv.finiteDimensional
  | succ j ih =>
    letI := ih (E →L[ℝ] F)
    exact (continuousMultilinearCurryRightEquiv' ℝ j E F).symm.toLinearEquiv.finiteDimensional

/-- Polynomial evaluation on unit vectors, allowing redundant
multilinear representatives of a symmetric tensor. -/
def traceMap (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) :
    (E [×j]→L[ℝ] ℝ) →ₗ[ℝ] (Vel E → ℝ) where
  toFun a v := diag a v.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finite samples and continuous linear reconstruction. The range
representative need not be symmetric, only the diagonal is used. -/
structure Sampler (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) where
  points : Finset (Vel E)
  lift : (points → ℝ) →L[ℝ] (E [×j]→L[ℝ] ℝ)
  fixes : ∀ a, traceMap E j (lift (fun i => traceMap E j a i.val)) = traceMap E j a

/-- A projection obtained by interpolation exists in every dimension
and order. This avoids introducing an L² projection in the boundary step. -/
theorem sampler [FiniteDimensional ℝ E] (j : ℕ) : Nonempty (Sampler E j) := by
  classical
  letI := finite (E := E) j ℝ
  let S := traceMap E j
  obtain ⟨U,hU⟩ := (LinearMap.ker S).exists_isCompl
  let ev : Vel E → U →ₗ[ℝ] ℝ := fun v =>
    (LinearMap.proj v : (Vel E → ℝ) →ₗ[ℝ] ℝ).comp (S.comp U.subtype)
  have sep (a : U) (h : ∀ v ∈ univ, ev v a = 0) : a = 0 := by
    have hh : a.val ∈ (LinearMap.ker S) := LinearMap.mem_ker.mpr (funext fun v => h v (mem_univ v))
    exact Subtype.ext (show a.val = 0 from
      (hU.disjoint.le_bot (show a.val ∈ (LinearMap.ker S) ⊓ U from ⟨hh,a.property⟩)))
  obtain ⟨s,L,hL⟩ := finite_markers (E := ev) (A := univ) sep
  let f : ↥(univ : Set (Vel E)) → Vel E := Subtype.val
  let t := s.image f
  let π : ↥s → ↥t := fun i => ⟨f i.val,Finset.mem_image_of_mem f i.property⟩
  let restrict : (↥t → ℝ) →L[ℝ] (↥s → ℝ) :=
    ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (π i))
  refine ⟨⟨t,U.subtypeL.comp (L.comp restrict),?_⟩⟩
  intro a
  have ha : a ∈ (LinearMap.ker S) ⊔ U := by rw [hU.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨b,hb,d,hd,rfl⟩ := Submodule.mem_sup.mp ha
  have he : S (b+d) = S d := by rw [map_add,LinearMap.mem_ker.mp hb,zero_add]
  change S ((L (fun i => S (b+d) i.val.val)).val) = S (b+d)
  rw [he]
  exact congrArg (fun u : U => S u.val) (hL ⟨d,hd⟩)

variable {j : ℕ} (s : Sampler E j)

def Sampler.coeff (w : Vel E → ℝ) := s.lift (fun i => w i.val)
def Sampler.proj (w : Vel E → ℝ) := traceMap E j (s.coeff w)

theorem Sampler.smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {w : X × Vel E → ℝ} {x : X}
    (h : ∀ v, ContDiffAt ℝ ∞ (fun y => w (y,v)) x) :
    ContDiffAt ℝ ∞ (fun y => s.coeff (fun v => w (y,v))) x :=
  s.lift.contDiff.contDiffAt.comp x (contDiffAt_pi.mpr fun i => h i.val)

theorem Sampler.kill (w : Vel E → ℝ) :
    s.proj (fun v => w v - s.proj w v) = 0 := by
  have h := s.fixes (s.coeff w)
  have he : (fun i : s.points => w i.val - s.proj w i.val) =
      (fun i : s.points => w i.val) - (fun i => s.proj w i.val) := rfl
  change traceMap E j (s.lift (fun i => w i.val - s.proj w i.val)) = 0
  rw [he,map_sub,map_sub]
  exact sub_eq_zero.mpr h.symm

end
end OnePatch.Projection

