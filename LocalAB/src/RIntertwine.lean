import RFilter
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

set_option maxRecDepth 6000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*} (w : Setting Ψ)

omit [FiniteDimensional ℝ E] [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem spectral_derivative (z : Phase E) (hz : |z.1| < 1/4) :
    HasDerivAt (fun r => spectral w (ray z r))
      (-(principalSymbol w z * spectral w z)) 0 := by
  have hp := zero_lt_one.trans_le (s_one w)
  have hd := scalar_weight_deriv w.N (gap_nonneg w) (B_pos (s w) z.1 z.2.2 z.2.1 hp)
    (B_hasDerivAt (s w) z.1 z.2.2 z.2.1 0)
  have lim : Tendsto (ray z) (𝓝 0) (𝓝 z) := by
    simpa only [ray_zero] using (ray_diff z).continuousAt.tendsto
  have he : (fun r => spectral w (ray z r)) =ᶠ[𝓝 0]
      fun r => W w.N (gap w) (B (s w) z.1 z.2.2 z.2.1 r) := by
    filter_upwards [lim.eventually (show ∀ᶠ y : Phase E in 𝓝 z, |y.1| < 1/4 from
      (continuous_fst.abs.continuousAt.eventually (gt_mem_nhds hz)))] with r hr
    rw [spectral,bb,timeFactor_eq hr.le]
    rfl
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hd using 1
  simp only [principalSymbol,mm,spectral,bb,timeFactor_eq hz.le,Rational.first,
    Rational.l₁,scalarRational,B_zero,add_zero,zero_smul,sub_zero,zero_mul,mul_zero]
  ring

theorem move_rep (v : Test E) (z : Phase E) :
    HasDerivAt (fun r => rep v (ray z r)) (rep (action w (transport E Ψ) v) z) 0 :=
  (fourierFlow E w).move v z

theorem interchange (v : Test E) (z : Phase E) :
    rep (action w (transport E Ψ) (action w (filterOp E Ψ) v)) z +
    rep (action w (symOp E Ψ) (action w (filterOp E Ψ) v)) z =
    rep (action w (filterOp E Ψ) (action w (transport E Ψ) v)) z := by
  rcases lt_or_ge |z.1| (1/4) with hz | hz
  · have hd := (spectral_derivative w z hz).smul (move_rep w v z)
    have hm := move_rep w (action w (filterOp E Ψ) v) z
    simp_rw [filter_acts w v] at hm
    rw [hm.unique hd,ray_zero,principal_acts w,filter_acts w,filter_acts w,
      smul_smul,neg_smul]
    abel
  · rw [rep_zero _ z hz,rep_zero _ z hz,rep_zero _ z hz,add_zero]

/-- Exact free transport conjugation. -/
theorem intertwine :
    (transport E Ψ + symOp E Ψ) * filterOp E Ψ = filterOp E Ψ * transport E Ψ := by
  apply action_ext
  intro a v
  apply test_ext
  intro z
  change rep (action a (transport E Ψ) (action a (filterOp E Ψ) v) +
    action a (symOp E Ψ) (action a (filterOp E Ψ) v)) z = _
  rw [map_add,SchwartzMap.add_apply]
  exact interchange a v z

theorem conjugation : filterOp E Ψ * transport E Ψ * recoverOp E Ψ =
    transport E Ψ + symOp E Ψ := by
  rw [← intertwine,mul_assoc,filter_unit.1,mul_one]

end
end OnePatch.Angular.Calculus.Realization
