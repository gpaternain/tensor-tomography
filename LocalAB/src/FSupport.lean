import FLocal
open Real

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

open OnePatch.Packets
set_option maxRecDepth 6500
set_option maxHeartbeats 600000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
variable {Ψ : ℝ → Type*}
    {U : (Family E Ψ)ˣ} {P F χ D : Family E Ψ}


/-- The two unfiltered sources and all scalar bounds are fixed before N.
The local restriction seminorms may depend on the setting. -/
structure TubeData (w : Setting Ψ) (U : (Family E Ψ)ˣ) (P χ D : Family E Ψ)
    (u f g : Test E) (K C c L : ℝ) where
  eq : action w (transport E Ψ + P) u = f
  pert : action w P u = g
  core : Test E → ℝ
  ends : Test E → ℝ
  source : LocalInput w f K C c core
  boundary : LocalInput w u K C c ends
  bound : 0 ≤ L
  attenuate : ∀ y, ‖action w (U.val : Family E Ψ) y‖ ≤
    core y + exp (-10*w.N)*‖y‖
  exterior : ∀ y, ‖action w (U.val : Family E Ψ) (action w (χ-1) y)‖ ≤
    exp (-10*w.N)*‖y‖
  transition : ∀ y, ‖action w (U.val : Family E Ψ) (action w D y)‖ ≤
    w.N * L * ends y

def forceCost (A : ℝ) (u f g : Test E) (K C L : ℝ) :=
  localCost A f K C + upper A f * price 16 + upper A g * price 16 +
    L * localCost A u K C * price 1

variable {w : Setting Ψ} {u f g : Test E} {K C c L : ℝ}

theorem TubeData.bound_source (h : TubeData w U P χ D u f g K C c L) :
    ‖action w (U.val : Family E Ψ) (action w (filterOp E Ψ) f)‖ ≤
      (localCost w.A f K C + upper w.A f * price 16) * (1/3)^w.N := by
  rw [add_mul]
  refine (h.attenuate _).trans (add_le_add (h.source.bound.trans ?_) (filter_tail w f))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) h.source.positive

theorem TubeData.bound_transition (h : TubeData w U P χ D u f g K C c L) :
    ‖action w (U.val : Family E Ψ) (action w D (action w (filterOp E Ψ) u))‖ ≤
      (L * localCost w.A u K C * price 1) * (1/3)^w.N :=
  (h.transition _).trans ((mul_le_mul_of_nonneg_left h.boundary.bound
    (mul_nonneg (Nat.cast_nonneg _) h.bound)).trans
      (local_price w.N h.boundary.positive h.bound))


theorem force_triangle {X B : Type*} [NormedAddCommGroup X] [Ring B]
    (α : B →+* AddMonoid.End X) (J W T Q A : B) (x y z : X)
    (hy : α T x = y) (hz : α Q x = z)
    {G : B} {a b c d : ℝ}
    (h₁ : ‖α J (α W y)‖ ≤ a*d) (h₂ : ‖α J (α A (α W z))‖ ≤ b*d)
    (h₃ : ‖α J (α G (α W x))‖ ≤ c*d) :
    ‖α (J*(W*T+A*W*Q+G*W)) x‖ ≤ (a+b+c)*d := by
  rw [map_mul,map_add,map_add,map_mul,map_mul,map_mul,map_mul]
  change ‖α J ((α W (α T x) + α A (α W (α Q x))) + α G (α W x))‖ ≤ _
  rw [hy,hz,map_add,map_add,add_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)

theorem TubeData.forcing_le (h : TubeData w U P χ D u f g K C c L) :
    ‖action w (forcing U P χ D) u‖ ≤ forceCost w.A u f g K C L * (1/3)^w.N := by
  unfold forcing forceCost
  exact force_triangle (action w) (U.val : Family E Ψ) (filterOp E Ψ)
    (transport E Ψ+P) P (χ-1) u f g h.eq h.pert (G := D)
    h.bound_source ((h.exterior _).trans (filter_tail w g)) h.bound_transition

end
end OnePatch.Angular.Calculus.Realization
