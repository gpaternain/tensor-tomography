import KTrace
import RChartSymbol
import RCellPolynomial

/-! The real symbol and its analytic continuation in arbitrary degree. -/
namespace OnePatch.Physical.Geometry.Contour
namespace BoxFrame
open Recenter Boxes Concrete Set Metric MeasureTheory NormalTail
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 190000

variable {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Fintype ι] [DecidableEq ι]
    {a : ℝ} {E : ι → V} {e : V →ₗ[ℝ] (ι → ℝ)} {A : Acceleration V}

theorem degree_real_polynomials (ℓ : ℕ) (o : Ortho E e) (hA : ContDiff ℝ ∞ A) (i : Index V a)
    (h : ℝ) (x : Coord V) (t : Coef (Phase V)) (u : ℝ) (ht : t.val (x,0) = -(u:ℂ)) :
    let y := spatial (place a i.val x)
    let w := diagonalAcceleration A y.1 (1,u,y.2)
    let p := projectiveField (y,u) w
    let d := depth a i.val
    let s := cellForm E e (gamma E e hA i) i h ((ℓ+1 : ℕ) : ℝ)
    (SprayPoly.eval s.q t).val (x,0) = (d : ℂ) * (p.2 : ℂ) ∧
    (∀ j, (SprayPoly.eval (fun l => s.g (j,l)) t).val (x,0) = (e p.1.2 j : ℂ)) ∧
    (SprayPoly.eval s.c t).val (x,0) =
      -Complex.I * (h:ℂ) * (d:ℂ) * ((ℓ:ℂ)*(w.1:ℂ)) := by
  intro y w p d s
  let Γ := gamma E e hA i
  let b := slope e i
  have hv : (-t).val (x,0) = (u:ℂ) := (congrArg Neg.neg ht).trans (neg_neg _)
  have hs : (SprayPoly.G Γ b (-t) SprayPoly.S).val (x,0) = (w.1 : ℂ) :=
    accel_real o i x _ _ hv _
  have hy : (SprayPoly.G Γ b (-t) SprayPoly.Y).val (x,0) = (w.2.1 : ℂ) :=
    accel_real o i x _ _ hv _
  have hz (j : ι) : (SprayPoly.G Γ b (-t) (.inr j)).val (x,0) = (e w.2.2 j : ℂ) :=
    accel_real o i x _ _ hv _
  refine ⟨?_,?_,?_⟩
  · change (SprayPoly.eval (SprayPoly.q Γ b d) t).val (x,0) = _
    rw [SprayPoly.q_eq]
    change (d:ℂ)*((SprayPoly.G Γ b (-t) SprayPoly.Y).val (x,0) -
      (-t).val (x,0)*(SprayPoly.G Γ b (-t) SprayPoly.S).val (x,0)) =
      (d:ℂ)*((w.2.1 - w.1*u : ℝ) : ℂ)
    rw [hs,hy,hv,Complex.ofReal_sub,Complex.ofReal_mul,mul_comm (u:ℂ)]
  · intro j
    change (SprayPoly.eval (fun l => SprayPoly.g Γ b (j,l)) t).val (x,0) = _
    rw [SprayPoly.g_eq]
    change (SprayPoly.G Γ b (-t) (.inr j)).val (x,0) -
      (slope e i j).val (x,0)*(SprayPoly.G Γ b (-t) SprayPoly.S).val (x,0) =
      (e (w.2.2 - w.1 • y.2) j : ℂ)
    rw [hz,hs,slope_real,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_mul,mul_comm (w.1:ℂ)]
  · change (SprayPoly.eval (SprayPoly.c Γ b d h ((ℓ+1 : ℕ) : ℝ)) t).val (x,0) = _
    rw [SprayPoly.c_eq]
    change -Complex.I * (h:ℂ) * (d:ℂ) * (((((ℓ+1 : ℕ):ℝ)-1:ℝ):ℂ)*
      (SprayPoly.G Γ b (-t) SprayPoly.S).val (x,0)) = _
    rw [hs]
    norm_num

end

open Recenter Boxes Concrete Set Metric MeasureTheory
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 210000

variable {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Fintype ι] [DecidableEq ι] {E : ι → V} {e : V →ₗ[ℝ] (ι → ℝ)}
    {a : ℝ} {A : Acceleration V}

theorem degree_symbol_real (ℓ : ℕ) (o : Ortho E e) (hA : ContDiff ℝ ∞ A) (i : Index V a)
    (x : Coord V) (t : ℝ) (u w : ℂ) (D : Site V →L[ℝ] ℂ) :
    let y := spatial (place a i.val x)
    let v := diagonalAcceleration A y.1 (1,t,y.2)
    let p := projectiveField (y,t) v
    let h := (Recenter.R i)⁻¹
    let s := cellForm E e (gamma E e hA i) i h ((ℓ+1 : ℕ) : ℝ)
    cellSymbol s i (x,0) t u w (fun b => D ((siteAxis i b).1,(siteAxis i b).2.1)) =
      -Complex.I * (h:ℂ) * (depth a i.val : ℂ) * (D p.1 + (p.2:ℂ)*w + ((ℓ:ℂ)*(v.1:ℂ))*u) := by
  intro y v p h s
  let t' : Coef (Phase V) := (-(t:ℂ)) • (1 : Coef (Phase V))
  have ht : t'.val (x,0) = -(t:ℂ) := mul_one _
  obtain ⟨hq,hg,hc⟩ := degree_real_polynomials ℓ o hA i h x t' t ht
  change (SprayPoly.eval s.q t').val (x,0) = (depth a i.val : ℂ) * (p.2:ℂ) at hq
  change ∀ j, (SprayPoly.eval (fun l => s.g (j,l)) t').val (x,0) = (e p.1.2 j : ℂ) at hg
  change (SprayPoly.eval s.c t').val (x,0) = -Complex.I * (h:ℂ) * (depth a i.val : ℂ) * ((ℓ:ℂ)*(v.1:ℂ)) at hc
  have hb (j : ι) : (s.b j).val (x,0) = (e x.2.2.2.1 j : ℂ) := by
    change (e x.2.2.2.1 j : ℂ) + Complex.I * (e 0 j : ℂ) = _
    simp
  rw [symbol_sum s i _ _ _ _ _ t' ht]
  simp only [hq,hg,hc,hb]
  have he :
      D (site i s.S) + (t:ℂ) * D (site i s.Y) +
      (∑ j, (e x.2.2.2.1 j : ℂ) * D (site i (s.Z j))) +
      (∑ j, (e p.1.2 j : ℂ) * D (site i (s.U j))) =
        (depth a i.val : ℂ) * D p.1 := projective_sum o i x t v D
  change -Complex.I * (h:ℂ) * (D (site i s.S) + (t:ℂ) * D (site i s.Y) +
      (∑ j, (e x.2.2.2.1 j : ℂ) * D (site i (s.Z j))) +
      (∑ j, (e p.1.2 j : ℂ) * D (site i (s.U j))) +
      (depth a i.val : ℂ) * (p.2:ℂ) * w) +
      -Complex.I * (h:ℂ) * (depth a i.val : ℂ) * ((ℓ:ℂ)*(v.1:ℂ)) * u = _
  rw [he]
  ring

end
end BoxFrame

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

theorem DegreeSlopeData.symbol_analytic {ℓ : ℕ} (g : DegreeSlopeData ℓ T ρ r F P H)
    (s : Form (Phase V) ι) (i : Index V a₀) (x : Coord V)
    (hy : y ∈ ball 0 r) (hz : T/2 ≤ ‖z‖) :
    AnalyticAt ℂ (exteriorSymbol s i x H y) z := by
  have ha := exterior_of_joint isOpen_ball (by linarith [g.positive] : T/4 < T/2)
    (fun x hx z hz => (g.smooth x hx z hz).of_le
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) g.holo
  obtain ⟨h,d⟩ := ha y hy z hz
  have hb : AnalyticAt ℂ (fun w : ℂ => -w) z := analyticAt_id.neg
  unfold exteriorSymbol cellSymbol
  dsimp only
  apply AnalyticAt.fun_add
  · apply AnalyticAt.fun_add
    · apply AnalyticAt.fun_add
      · apply AnalyticAt.fun_add
        · apply AnalyticAt.fun_add
          · exact analyticAt_const.fun_mul (d _)
          · exact analyticAt_const.fun_mul (analyticAt_const.fun_mul (hb.fun_mul (d _)))
        · apply Finset.univ.analyticAt_sum
          intro j _
          exact analyticAt_const.fun_mul (analyticAt_const.fun_mul (d _))
      · apply Finset.univ.analyticAt_sum
        intro j _
        exact analyticAt_const.fun_mul (analyticAt_const.fun_mul ((hb.fun_pow _).fun_mul h.deriv))
    · apply Finset.univ.analyticAt_sum
      intro j _
      exact analyticAt_const.fun_mul (analyticAt_const.fun_mul ((hb.fun_pow _).fun_mul (d _)))
  · apply Finset.univ.analyticAt_sum
    intro j _
    exact analyticAt_const.fun_mul ((hb.fun_pow _).fun_mul h)

theorem DegreeSlopeData.symbol_extend {ℓ : ℕ} (g : DegreeSlopeData ℓ T ρ r F P H)
    (hy : y ∈ ball 0 r) {N : ℕ} {c : ℕ → ℂ}
    (hs : ∀ᶠ t : ℝ in atTop, exteriorSymbol s i x H y t =
        ∑ n ∈ Finset.range N, (t:ℂ)^((N:ℤ)-1-n) * c n) :
    ∀ z : ℂ, T/2 ≤ ‖z‖ → exteriorSymbol s i x H y z =
      ∑ n ∈ Finset.range N, z^((N:ℤ)-1-n) * c n := by
  apply exterior_unique (g := fun z => ∑ n ∈ Finset.range N, z^((N:ℤ)-1-n) * c n)
    (fun _ hz => g.symbol_analytic s i x hy hz) _ hs
  intro z _
  refine (Finset.range N).analyticAt_sum
    (f := fun (n : ℕ) (z : ℂ) => z^((N:ℤ)-1-n) * c n) ?_
  intro n hn
  have hid : AnalyticAt ℂ (fun z : ℂ => z) z := analyticAt_id
  have h : (0:ℤ) ≤ (N:ℤ)-1-n := by
    have := Finset.mem_range.mp hn
    omega
  exact (hid.fun_zpow_nonneg h).fun_mul analyticAt_const

end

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

private theorem degree_circle_tangent (T θ : ℝ) :
    HasDerivAt (point T) (Complex.I * point T θ) θ := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := by
    simpa using (hasDerivAt_id' θ).ofReal_comp
  unfold point
  convert ((h.mul_const Complex.I).cexp.const_mul (T : ℂ)) using 1
  ring

theorem DegreeSlopeData.cell_polynomial {ℓ : ℕ} (g : DegreeSlopeData ℓ T ρ r F P H)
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
      (degree_circle_tangent _ _)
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
