import SpraySplit

/-! Symmetry of the full real and imaginary parts with local reality
of the coefficients. The reference phase cancels in the sum. -/
namespace OnePatch.Physical.Normal
open Concrete MeasureTheory Curvature Complex Perturbation
open scoped InnerProductSpace ComplexConjugate
noncomputable section

section Real
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω : Set X} {φ : Coef X}

def RealOn (Ω : Set X) (a : Coef X) := ∀ x ∈ Ω, conj (a.val x) = a.val x

theorem RealOn.partialD (ho : IsOpen Ω) (hr : RealOn Ω φ) (x : X) :
    RealOn Ω (dc x φ) := by
  intro p hp
  have he : (conjCLE.toContinuousLinearMap ∘ φ.val) =ᶠ[nhds p] φ.val :=
    Filter.eventuallyEq_of_mem (ho.mem_nhds hp) (fun y hy => hr y hy)
  have hd := conjCLE.toContinuousLinearMap.hasFDerivAt.comp p
    (diff_of_smooth (coeff_smooth φ) p).hasFDerivAt
  have hz := he.fderiv_eq (𝕜 := ℝ)
  rw [hd.fderiv] at hz
  exact DFunLike.congr_fun hz x

end Real

section Algebra
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {P Q : Op E}

theorem sym_add (hp : Model.Sym P) (hq : Model.Sym Q) : Model.Sym (P+Q) := by
  intro u v
  simp only [LinearMap.add_apply,inner_add_left,inner_add_right,hp u v,hq u v]

theorem sym_sub (hp : Model.Sym P) (hq : Model.Sym Q) : Model.Sym (P-Q) := by
  intro u v
  simp only [LinearMap.sub_apply,inner_sub_left,inner_sub_right,hp u v,hq u v]

theorem sym_mul (hp : Model.Sym P) (hq : Model.Sym Q) (hc : Commute P Q) :
    Model.Sym (P*Q) := by
  intro u v
  rw [Module.End.mul_apply,hp,hq,← Module.End.mul_apply,← hc.eq]

theorem sym_scale (hp : Model.Sym P) (s : ℝ) : Model.Sym ((s:ℂ) • P) := by
  intro u v
  rw [LinearMap.smul_apply,LinearMap.smul_apply,inner_smul_left,inner_smul_right,
    conj_ofReal,hp]

theorem sym_sum {ι : Type*} [Fintype ι] {g : ι → Op E} (h : ∀ j, Model.Sym (g j)) :
    Model.Sym (∑ j, g j) := by
  intro u v
  simp only [LinearMap.sum_apply,sum_inner,inner_sum,h _ u v]

theorem sym_mix {T Y t y : Op E} (ht : Model.Sym T) (hy : Model.Sym Y)
    (ht' : Model.Sym t) (hy' : Model.Sym y) (he : Y*t - t*Y = T*y - y*T) :
    Model.Sym (t*Y + T*y) := by
  intro u v
  have he' : Y*t + y*T = t*Y + T*y := by rw [sub_eq_iff_eq_add.mp he]; abel
  rw [LinearMap.add_apply,inner_add_left,Module.End.mul_apply,Module.End.mul_apply,
    ht',hy,ht,hy',←inner_add_right,←Module.End.mul_apply,←Module.End.mul_apply,
    ←LinearMap.add_apply,he']

end Algebra

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    {μ : Measure X} [μ.IsAddHaarMeasure] {Ω : Set X}
    (s : Form X ι) (F : Model.Frame ι (mult μ Ω)) (h A : ℝ) (φ₀ φ : Coef X)

structure Reality (F : Model.Frame ι (mult μ Ω)) (φ : Coef X) : Prop where
  openΩ : IsOpen Ω
  phase : RealOn Ω φ
  U : ∀ j, RealOn Ω (F.u j)
  beta : ∀ j, RealOn Ω (F.β j)

omit [FiniteDimensional ℝ X] in
theorem sym_r {a : Coef X} (hr : RealOn Ω a) : Model.Sym (mult μ Ω a) := sym_real hr

theorem sym_d (x : X) (h : ℝ) : Model.Sym (Model.D (coord μ Ω x) h) := symmetric x h

theorem sym_coeff {x : X} {a : Coef X} (h : ℝ) (hr : RealOn Ω a) (hf : dc x a = 0) :
    Model.Sym (mult μ Ω a * Model.D (coord μ Ω x) h) := by
  apply sym_mul (sym_r hr) (sym_d x h)
  have hc := Model.cDM (coord μ Ω x) a h
  rw [Curvature.comm,show (coord μ Ω x).d a = 0 from hf,map_zero,smul_zero] at hc
  exact (sub_eq_zero.mp hc).symm

variable [Fintype ι]

theorem sym_u_model (he : Matches s F) (hr : Reality F φ) :
    Model.Sym (F.U h) := by
  rw [Model.Frame.U,he.S,he.T,he.Y]
  apply sym_add (sym_sub (sym_d s.S h) (sym_mul (sym_d s.T h)
    (sym_d s.Y h) (commute_D μ Ω s.T s.Y h)))
  apply sym_sum
  intro j
  have h₁ := (F.fu j).2.2.2 j
  rw [he.Z] at h₁ ⊢
  exact sym_coeff h (hr.U j) h₁

omit [FiniteDimensional ℝ X] in
theorem sym_real_weight (hr : Reality F φ) :
    Model.Sym (mult μ Ω (aReal s F A φ)) := by
  have hreal (x : X) := hr.phase.partialD hr.openΩ x
  apply sym_real
  intro p hp
  change conj (((A:ℂ)^2 * ((dc s.T φ).val p * (dc s.Y φ).val p)) +
    (∑ j, (A:ℂ) • (F.β j * dc (s.Z j) φ) : Coef X).val p) = _
  have he : (∑ j, (A:ℂ) • (F.β j * dc (s.Z j) φ) : Coef X).val p =
      ∑ j, (A:ℂ) * ((F.β j).val p * (dc (s.Z j) φ).val p) := by
    rw [show ∀ a : Coef X, a.val = (smooth X).val a from fun _ => rfl,map_sum,Finset.sum_apply]
    rfl
  rw [map_add,map_mul,map_mul,map_pow,conj_ofReal,hreal _ p hp,hreal _ p hp]
  congr 1
  rw [he,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_mul,conj_ofReal,hr.beta j p hp,hreal _ p hp]

theorem symmetricU (he : Matches s F) (hr : Reality F φ)
    (b : ℝ) (c : DualTail (μ := μ) (Ω := Ω) s h A φ → ℝ) :
    Model.Sym (F.U h + block (f s F h A φ b c)) := by
  rw [f_eq]
  exact sym_add (sym_u_model s F h φ he hr)
    (sym_add (sym_real_weight s F A φ hr) (sym_pair _ _ _))

omit [FiniteDimensional ℝ X] in
set_option maxHeartbeats 900000 in
theorem imag_weight_eq (he : Matches s F) :
    let M := mult μ Ω
    let D := fun x => Model.D (coord μ Ω x) h
    F.V h A φ₀ + gOp s F h A φ₀ φ =
      (A:ℂ) • ((M (dc s.T φ) * D s.Y + D s.T * M (dc s.Y φ)) -
        M (dc s.S φ) - ∑ j, M (F.u j * dc (s.Z j) φ)) +
      ∑ j, M (F.β j) * D (s.Z j) := by
  have hc := Model.cDM (coord μ Ω s.T) (dc s.Y φ) h
  rw [Curvature.comm] at hc
  dsimp only [Model.Frame.V,gOp,aImag]
  simp only [he.S,he.T,he.Y,he.Z,map_add,map_neg,map_sub,map_sum,map_smul,
    smul_mul_assoc,← Finset.smul_sum,Finset.sum_neg_distrib]
  rw [sub_eq_iff_eq_add.mp hc]
  simp only [coord,sub_mul,smul_add,smul_sub,smul_neg]
  abel

omit [Fintype ι] in
theorem sym_cross (hr : Reality F φ) :
    Model.Sym (mult μ Ω (dc s.T φ) * Model.D (coord μ Ω s.Y) h +
      Model.D (coord μ Ω s.T) h * mult μ Ω (dc s.Y φ)) := by
  apply sym_mix (sym_d _ h) (sym_d _ h)
    (sym_r (hr.phase.partialD hr.openΩ _)) (sym_r (hr.phase.partialD hr.openΩ _))
  rw [← Curvature.comm,← Curvature.comm,Model.cDM,Model.cDM]
  exact congrArg (fun a => (-I*(h:ℂ)) • mult μ Ω a) ((compatible μ Ω s.Y s.T).1 φ)

theorem symmetricV (he : Matches s F) (hr : Reality F φ)
    (d : Unit ⊕ Bool → ℝ) (e : DualTail (μ := μ) (Ω := Ω) s h A φ → ℝ) :
    Model.Sym (F.V h A φ₀ + block (g s F h A φ₀ φ d e)) := by
  rw [g_eq,← add_assoc,imag_weight_eq s F h A φ₀ φ he]
  refine sym_add (sym_add (sym_scale (sym_sub (sym_sub (sym_cross s F h φ hr)
    (sym_r (hr.phase.partialD hr.openΩ s.S))) ?_) A) ?_) (sym_pair _ _ _)
  · apply sym_sum
    intro j
    apply sym_r
    intro x hx
    change conj ((F.u j).val x * (dc (s.Z j) φ).val x) = _
    rw [map_mul,hr.U j x hx,hr.phase.partialD hr.openΩ _ x hx]
    rfl
  · apply sym_sum
    intro j
    have h₁ := (F.fb j).2.2.2 j
    rw [he.Z] at h₁
    exact sym_coeff h (hr.beta j) h₁

end
end OnePatch.Physical.Normal
