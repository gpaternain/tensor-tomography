import PMFinite
/-! The projective acceleration as a sum of the allowed spray monomials. -/
namespace OnePatch.Physical.Geometry.Contour
open Filter Function Module Real OnePatch.Angular.Calculus.Realization
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6400

namespace ProjectiveTerms
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

abbrev Slot (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := Option (Index E)
abbrev Output (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Option (Index E ⊕ Index E)
abbrev Term (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Slot E × Slot E × Output E

def axis : Slot E → ℝ × E
  | none => (1,0)
  | some i => (0,sprayAxis i)

def coord : Slot E → E → ℝ
  | none => fun _ => 1
  | some i => fun q => ⟪sprayAxis i,q⟫

theorem sum_axis (q : E) : ∑ i : Slot E, coord i q • axis i = (1,q) := by
  rw [Fintype.sum_option]
  apply Prod.ext
  · simp [Prod.fst_sum,coord,axis]
  · simpa [Prod.snd_sum,coord,axis,sprayAxis] using (stdOrthonormalBasis ℝ E).sum_repr' q

def quadratic : Slot E → Slot E → SprayShape E
  | none, none => .scalar
  | some i, none => .linear i
  | none, some j => .linear j
  | some i, some j => .quadratic i j

def cubic : Slot E → Slot E → Index E → SprayShape E
  | none, none, k => .linear k
  | some i, none, k => .quadratic i k
  | none, some j, k => .quadratic j k
  | some i, some j, k => .cubic i j k

theorem quadratic_symbol (i j : Slot E) (q : E) :
    (quadratic i j).symbol q = coord i q * coord j q := by
  cases i <;> cases j <;> simp [quadratic, SprayShape.symbol, coord]

theorem cubic_symbol (i j : Slot E) (k : Index E) (q : E) :
    (cubic i j k).symbol q = coord i q * coord j q * ⟪sprayAxis k,q⟫ := by
  cases i <;> cases j <;> simp [cubic, SprayShape.symbol, coord]

def shape (i j : Slot E) : Output E → SprayShape E
  | some (.inr k) => cubic i j k
  | _ => quadratic i j

def tail : Output E → TailShape E
  | none => .unit
  | some (.inl k) => .slope k
  | some (.inr k) => .slope k

def extract : Output E → (ℝ × E) →L[ℝ] ℝ
  | none => ContinuousLinearMap.fst ℝ ℝ E
  | some (.inl k) => -((innerSL ℝ (sprayAxis k)).comp (ContinuousLinearMap.snd ℝ ℝ E))
  | some (.inr _) => ContinuousLinearMap.fst ℝ ℝ E

def project (q : E) : (ℝ × E) →L[ℝ] (ℝ × E) :=
  let F := ContinuousLinearMap.fst ℝ ℝ E
  F.prod (ContinuousLinearMap.snd ℝ ℝ E - F.smulRight q)

omit [FiniteDimensional ℝ E] in
theorem project_apply (q : E) (w : ℝ × E) :
    project q w = (w.1,w.2 - w.1 • q) := rfl

theorem sum_output (q : E) (i j : Slot E) (w : ℝ × E) (ε : ℝ) :
    (∑ k : Output E, (ε * extract k w * (shape i j k).symbol q) •
      ((tail k).r, (tail k).u)) =
        ε • (coord i q • (coord j q • project q w)) := by
  rw [Fintype.sum_option,Fintype.sum_sum_type]
  apply Prod.ext
  · simp [Prod.fst_sum,shape,tail,extract,TailShape.r,quadratic_symbol,project_apply]
    ring
  · simp [Prod.snd_sum,shape,tail,extract,TailShape.u,quadratic_symbol,cubic_symbol,
      project_apply]
    let b := stdOrthonormalBasis ℝ E
    have ss (x : E) : ∑ k : Index E, ⟪sprayAxis k,x⟫ • sprayAxis k = x :=
      b.sum_repr' x
    have h (x y : E) : ε • coord i q • coord j q • (x - w.1 • y) =
        (∑ k : Index E, ε • coord i q • coord j q • ⟪sprayAxis k,x⟫ • sprayAxis k) -
          ∑ k : Index E, ε • coord i q • coord j q • w.1 • ⟪sprayAxis k,y⟫ • sprayAxis k := by
      simp only [← Finset.smul_sum,ss,smul_sub]
    rw [h,sub_eq_add_neg]
    simp only [← Finset.sum_neg_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      module
    · apply Finset.sum_congr rfl
      intro k _
      module

theorem sum_terms (A : (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] (ℝ × E)) (q : E) (ε : ℝ) :
    (∑ i : Term E, (ε * extract i.2.2 (A (axis i.1) (axis i.2.1)) *
      (shape i.1 i.2.1 i.2.2).symbol q) •
      ((tail i.2.2).r,(tail i.2.2).u)) =
      ε • project q (A (1,q) (1,q)) := by
  simp only [Fintype.sum_prod_type,sum_output]
  conv_rhs => rw [← sum_axis q]
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_comm (coord j q) (coord i q)]

end ProjectiveTerms
end
end OnePatch.Physical.Geometry.Contour
