import ScaleWeightDual

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

open MulOpposite

variable (D : Type*) [NormedAddCommGroup D] [InnerProductSpace ℝ D]

/-- The adjoint is required to preserve the same test domain. No extension to
a bounded operator on its completion is required. -/
def pairs : Subring (Module.End ℝ D × (Module.End ℝ D)ᵐᵒᵖ) where
  carrier := {P | ∀ v u, ⟪P.1 v,u⟫ = ⟪v,P.2.unop u⟫}
  zero_mem' := by intro v u; change ⟪(0:D),u⟫ = ⟪v,(0:D)⟫; simp
  one_mem' := by intro v u; rfl
  add_mem' := by
    intro P Q hp hq v u
    change ⟪P.1 v + Q.1 v,u⟫ = ⟪v,P.2.unop u + Q.2.unop u⟫
    rw [inner_add_left, inner_add_right, hp v u,hq v u]
  neg_mem' := by
    intro P hp v u
    change ⟪-(P.1 v),u⟫ = ⟪v,-(P.2.unop u)⟫
    rw [inner_neg_left,inner_neg_right,hp v u]
  mul_mem' := by
    intro P Q hp hq v u
    change ⟪P.1 (Q.1 v),u⟫ = ⟪v,Q.2.unop (P.2.unop u)⟫
    rw [hp (Q.1 v) u,hq v (P.2.unop u)]

abbrev Op := ↥(pairs D)
variable {D}

def bundle (P Q : Module.End ℝ D) (h : ∀ v u, ⟪P v,u⟫ = ⟪v,Q u⟫) : Op D :=
  ⟨(P,op Q),h⟩

instance : Star (Op D) where
  star P := bundle P.val.2.unop P.val.1 (by
    intro v u
    rw [real_inner_comm,← P.property u v,real_inner_comm])

instance : StarRing (Op D) where
  star_involutive _ := rfl
  star_mul _ _ := rfl
  star_add _ _ := rfl

def applyOp : Op D →+* AddMonoid.End D where
  toFun P := P.val.1.toAddMonoidHom
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem adjoint (P : Op D) (u v : D) :
    ⟪applyOp (star P) u,v⟫ = ⟪u,applyOp P v⟫ := (star P).property u v

theorem op_ext {P Q : Op D} (h : ∀ v, applyOp P v = applyOp Q v) : P = Q := by
  apply Subtype.ext
  apply Prod.ext
  · exact LinearMap.ext h
  · apply unop_injective
    apply LinearMap.ext
    intro u
    apply ext_inner_right ℝ
    intro v
    exact (adjoint P u v).trans (by rw [h v, ← adjoint]; rfl)

variable {Ω : Type*}

def action (w : Ω) : (Ω → Op D) →+* AddMonoid.End D where
  toFun P := applyOp (P w)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem action_ext {P Q : Ω → Op D} (h : ∀ w v, action w P v = action w Q v) : P = Q :=
  funext fun w => op_ext (h w)

theorem action_adj (w : Ω) (P : Ω → Op D) (u v : D) :
    ⟪action w (star P) u,v⟫ = ⟪u,action w P v⟫ := adjoint (P w) u v

end
end OnePatch.Angular.Calculus.Realization
