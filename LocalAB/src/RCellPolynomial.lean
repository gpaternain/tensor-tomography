import RCellSlice

/-! Vanishing of the full rescaled spray on the real slice if the
exterior symbol is polynomial on the positive real tail. -/
namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter CoreNorm Concrete Recenter Metric Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] {a₀ c q T δ d B A M σ₀ K C₁ K₁ K₂ rank h L : ℝ}
    {E : ι → V}

variable {U : CSite V → ℝ →ᵇ ℂ} {H : Site V → ℂ → ℂ} {r ρ : ℝ}
    {F : Space V → ℝ × V → ℂ} {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {s : Form (Phase V) ι} {i : Index V a₀} {x : Coord V}
    {y : Site V} {z : ℂ}
open Laurent.Circle
open scoped ENat

private theorem circle_tangent (T θ : ℝ) :
    HasDerivAt (point T) (Complex.I * point T θ) θ := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := by
    simpa using (hasDerivAt_id' θ).ofReal_comp
  unfold point
  convert ((h.mul_const Complex.I).cexp.const_mul (T : ℂ)) using 1
  ring

theorem SlopeData.cell_polynomial (g : SlopeData T ρ r F P H)
    (hy : y ∈ ball 0 r) (hu : ContDiff ℝ ∞ U)
    (he : ∀ᶠ p in 𝓝 y, ∀ θ, U (cellEmbed p) θ = H p (point (T/2) θ))
    (hy' : spatial (place a₀ i.val x) = y)
    (hT : s.T = radial V) (hS : s.S.1.2.2.2.2 = 0)
    (hY : s.Y.1.2.2.2.2 = 0) (hZ : ∀ j, (s.Z j).1.2.2.2.2 = 0)
    (hU : ∀ j, (s.U j).1.2.2.2.2 = 0) (hr : ∀ y, s.r.val y = y.1.2.2.2.2)
    (hS' : s.S.2 = 0) (hY' : s.Y.2 = 0) (hZ' : ∀ j, (s.Z j).2 = 0)
    (hU' : ∀ j, (s.U j).2 = 0)
    {N : ℕ} {c : ℕ → ℂ}
    (hs : ∀ᶠ t : ℝ in atTop, exteriorSymbol s i x H y t =
        ∑ n ∈ Finset.range N, (t:ℂ)^((N:ℤ)-1-n) * c n) :
    cellOperator s (R i)⁻¹ (unbuffered T U i) (x,0) = 0 := by
  have ha := exterior_of_joint isOpen_ball (by linarith [g.positive] : T/4 < T/2)
    (fun x hx z hz => (g.smooth x hx z hz).of_le
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) g.holo
  have ht := half_pos g.positive
  obtain ⟨W,hW⟩ := circle_vertical ht ha
  have hu' : ⇑(U (complexPlace i (x,0))) = H y ∘ point (T/2) := by
    rw [cellPlace_embed,hy']
    exact funext he.self_of_nhds
  have hw (θ : ℝ) : HasDerivAt (U (complexPlace i (x,0)))
      (Complex.I * point (T/2) θ * W y θ) θ := by
    rw [hu',hW y hy θ]
    exact (ha _ hy _ (point_norm ht θ).symm.le).1.differentiableAt.hasDerivAt.scomp θ
      (circle_tangent _ _)
  have hend : U (complexPlace i (x,0)) (2*Real.pi) = U (complexPlace i (x,0)) 0 := by
    rw [hu']
    simp [point,Complex.exp_two_pi_mul_I]
  have hp : cellAction g.positive s i (x,0) U (W y) =
      ∑ n ∈ Finset.range N, mono ht ((N : ℤ)-1-n) (c n) := by
    ext θ
    change (BoundedContinuousFunction.evalCLM ℂ θ) (cellAction g.positive s i (x,0) U (W y)) =
      (BoundedContinuousFunction.evalCLM ℂ θ) (∑ n ∈ Finset.range N, mono ht ((N : ℤ)-1-n) (c n))
    rw [map_sum]
    simp only [BoundedContinuousFunction.evalCLM_apply,mono_apply,smul_eq_mul]
    rw [cell_site_eval g.positive hu he hy' hS' hY' hZ' hU' (hW y hy)]
    exact g.symbol_extend hy hs _ (point_norm ht θ).symm.le
  rw [cellAction_transform g.positive hu hT hS hY hZ hU hr hend hw,hp,transform_apply,
    polynomial_source ht]

end
end OnePatch.Physical.Geometry.Contour
