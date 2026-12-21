import PMPreserve

/-! A jointly smooth input, compactly supported inside the time slab,
can be used as the physical representative of a spectral test. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 7000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*} {P Q : Family E Ψ} {U : (Family E Ψ)ˣ}

theorem compact_schwartz {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : X → ℂ) (hs : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ∃ F : 𝓢(X,ℂ), ∀ x, F x = u x := by
  refine ⟨⟨u,hs,?_⟩,fun _ => rfl⟩
  intro k n
  let a (x : X) := ‖x‖ ^ k * ‖iteratedFDeriv ℝ n u x‖
  have ha : Continuous a := (continuous_norm.pow k).mul
    (hs.continuous_iteratedFDeriv (m := n) (mod_cast le_top)).norm
  have hb : HasCompactSupport a := (hc.iteratedFDeriv n).norm.mul_left (f := fun x => ‖x‖ ^ k)
  obtain ⟨C,hC⟩ := (hb.isCompact_range ha).exists_bound_of_continuousOn continuous_id.continuousOn
  exact ⟨C,fun x => (le_abs_self (a x)).trans (hC _ (Set.mem_range_self x))⟩

theorem physical_preimage (u : (ℝ × E) × E → ℂ)
    (hs : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (h : ∃ r : ℝ, r < 1/4 ∧ ∀ y : ℝ × E, ∀ q, r < |y.1| → u (y,q) = 0) :
    ∃ v : Test E, ∀ y q, physical v y q = u (y,q) := by
  obtain ⟨r,hr,h⟩ := h
  let L := (Homeomorph.prodAssoc ℝ E E).symm
  have hL : ContDiff ℝ ∞ (⇑L) :=
    (contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd
  obtain ⟨H,hH⟩ := compact_schwartz (u ∘ L) (hs.comp hL) (hc.comp_homeomorph L)
  let G := (physicalFactor E)⁻¹ • H
  have hg (t : ℝ) (z : E × E) : G (t,z) = (physicalFactor E)⁻¹ * u ((t,z.1),z.2) := by
    change ((physicalFactor E)⁻¹ • H) (t,z) = _
    rw [SchwartzMap.smul_apply,hH]
    rfl
  have hz (t : ℝ) (ht : r < |t|) (z : E × E) : G (t,z) = 0 := by
    rw [hg,h (t,z.1) z.2 ht,mul_zero]
  obtain ⟨F,_,hF⟩ := raw_preimage G (fun t ht => hz t (hr.trans_le ht))
  have hin : Inside F := by
    intro z htz
    have he : Continuous (fun y : Phase E => |y.1|) := continuous_abs.comp continuous_fst
    have ht : ∀ᶠ y : Phase E in 𝓝 z, r < |y.1| :=
      he.continuousAt.eventually (lt_mem_nhds (hr.trans_le htz))
    filter_upwards [ht] with y hy
    exact raw_zero_slice (F := F) (t := y.1) (fun x => (hF _ x).trans (hz _ hy x)) y.2
  have hp : physicalFactor E ≠ 0 :=
    mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (jac_pos _).ne'))
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (jac_pos _)).ne'))
  refine ⟨identify E ⟨F,hin⟩,?_⟩
  rintro ⟨t,x⟩ q
  rw [physical_raw,rep_identify]
  change physicalFactor E * rawPhysical F t (x,q) = _
  rw [hF,hg,mul_inv_cancel_left₀ hp]

end
end OnePatch.Angular.Calculus.Realization
