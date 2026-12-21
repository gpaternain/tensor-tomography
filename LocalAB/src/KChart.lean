import SCRegular

/-! Homogeneous extension into a projective contact chart. The exponent
is the degree of the primitive and can be zero. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 160000

variable {E V W Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p : E × V} {s : E → ℝ} {ev : V → W →ₗ[ℝ] ℝ}

/-- Local tensor representatives on a velocity chart. -/
def VelocityChart.tensorFields (c : VelocityChart E V) (k : ℕ) : Set (E × V → ℝ) :=
  {f | ∃ a : E → E [×k]→L[ℝ] ℝ, ContDiff ℝ ∞ a ∧
    f = fun x => a x.1 (fun _ => (c.θ x.2).val)}

def ContactChart.weighted (C : ContactChart Z ev p s) (k : ℕ) (w : E × V → ℝ)
    (y : Space Z) (q : ℝ × Z) : ℂ :=
  ↑(C.scale (y,q)^k * w (C.base y,C.dir (y,q)))

omit [NormedSpace ℝ V] in
theorem ContactChart.weighted_inverse (C : ContactChart Z ev p s) (k : ℕ) (w : E × V → ℝ) :
    ∀ᶠ x in 𝓝 p, ((C.v x).1 : ℂ)^k *
      C.weighted k w (C.χ x.1) ((C.v x).1⁻¹ • (C.v x).2) = ↑(w x) := by
  filter_upwards [C.inverse] with x hx
  rw [weighted,hx.1,hx.2.1,← Complex.ofReal_pow,← Complex.ofReal_mul,← mul_assoc,
    ← mul_pow,hx.2.2,one_pow,one_mul]

end
end OnePatch.Physical.Geometry.Contour
