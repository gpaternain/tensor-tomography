import RatioScalarMode
import ScaleWeightL2

/-! Realization in the full weighted Fourier scale, conditional only
on the specified multiplier action on transformed tests and the data
of that scale. -/
namespace OnePatch.Angular.Calculus.FourierData
open MeasureTheory Filter
noncomputable section
set_option maxHeartbeats 1400000

variable {Ω D E X α R : Type*} [AddCommGroup D] [Ring R]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [MeasurableSpace α]
    {F : FourierData Ω D E X α} {act : Ω → R →+* AddMonoid.End D}
    (along : Filter Ω) (size : Ω → ℝ) (small : Tendsto size along (nhds 0))
    (pos : ∀ ω, 0 ≤ size ω) {P : R}

omit [InnerProductSpace ℝ E] in
private theorem signed {k : Mode E X → ℝ}
    (h : ∀ ω v, ∀ᵐ z ∂F.μ, F.data ω (act ω P v) z = k (F.mode ω z) • F.data ω v z) :
    F.Dominated act P (fun p => |k p|) := by
  intro ω v
  filter_upwards [h ω v] with z hz
  rw [hz, norm_smul, Real.norm_eq_abs]

theorem bound_q₁ {i : E} (hi : ‖i‖ ≤ 1)
    (h : ∀ ω v, ∀ᵐ z ∂F.μ,
      F.data ω (act ω P v) z = (F.mode ω z).q₁ i • F.data ω v z) :
    Bound (F.scale along act size small pos) quotient P := by
  have h' := signed (k := fun p : Mode E X => p.q₁ i) (F := F) (P := P) (act := act) h
  apply F.multiplier along act size small pos h' (zero_le_one.trans ratioConstant_one)
  intro p b j t
  simpa using (p.ratio_weights b j t i i i hi hi hi).1

theorem bound_q₂ {i j : E} (hi : ‖i‖ ≤ 1) (hj : ‖j‖ ≤ 1)
    (h : ∀ ω v, ∀ᵐ z ∂F.μ,
      F.data ω (act ω P v) z = (F.mode ω z).q₂ i j • F.data ω v z) :
    Bound (F.scale along act size small pos) quotient P := by
  have h' := signed (k := fun p : Mode E X => p.q₂ i j) (F := F) (P := P) (act := act) h
  apply F.multiplier along act size small pos h' (show 0 ≤ 4 * ratioConstant^2 by positivity)
  intro p b d t
  simpa using (p.ratio_weights b d t i j j hi hj hj).2.1

theorem bound_q₃ {i j k : E} (hi : ‖i‖ ≤ 1) (hj : ‖j‖ ≤ 1) (hk : ‖k‖ ≤ 1)
    (h : ∀ ω v, ∀ᵐ z ∂F.μ,
      F.data ω (act ω P v) z = (F.mode ω z).q₃ i j k • F.data ω v z) :
    Bound (F.scale along act size small pos) quotient P := by
  have h' := signed (k := fun p : Mode E X => p.q₃ i j k) (F := F) (P := P) (act := act) h
  have hc := zero_le_one.trans ratioConstant_one
  apply F.multiplier along act size small pos h' (show 0 ≤ 22 * ratioConstant^3 by positivity)
  intro p b d t
  simpa using (p.ratio_weights b d t i j k hi hj hk).2.2

end
end OnePatch.Angular.Calculus.FourierData
