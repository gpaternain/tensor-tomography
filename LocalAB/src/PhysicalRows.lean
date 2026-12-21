import CutoffTheorem

/-!
Concrete hypotheses for the transverse commutator. In particular,
independence of the Gaussian from the real directions is required
only on the open cell. The term indices range over the normal ordered
part after removing D_S and the explicit conjugate slope times D_Z.
-/
namespace OnePatch.Physical
open MeasureTheory Curvature Model Perturbation Concrete
noncomputable section

variable {X ι κ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {Ω : Set X} {h B ρ : ℝ} {w : Test μ Ω}

def ordinary (Y : Direction (mult μ Ω) h) : Prop :=
  Y.op = 1 ∨ ∃ x : X, Y.op = D (coord μ Ω x) h

def vanishesOn (Ω : Set X) (f : Coef X) : Prop := ∀ x ∈ Ω, f.val x = 0

omit [BorelSpace X] [μ.IsAddHaarMeasure] in
theorem zero_mult {f : Coef X} (hf : vanishesOn Ω f) : mult μ Ω f = 0 := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  funext x
  change f.val x * u.val x = 0
  by_cases hx : x ∈ Ω
  · rw [hf x hx, zero_mul]
  · rw [Concrete.vanishes u hx, mul_zero]

theorem frozen_comm {f : Coef X} (Y : Direction (mult μ Ω) h)
    (hf : vanishesOn Ω (Y.d f)) : Commute (mult μ Ω f) Y.op := by
  have he := Y.rule f
  rw [zero_mult hf,smul_zero] at he
  exact (sub_eq_zero.mp he).symm

theorem radial_frozen_comm {f : Coef X} (T : Diff (mult μ Ω)) (h : ℝ)
    (hf : vanishesOn Ω (T.d f)) : Commute (mult μ Ω f) (D T h) := by
  have he := Model.cDM T f h
  rw [zero_mult hf,smul_zero] at he
  exact (sub_eq_zero.mp he).symm

theorem ordinary_comm {Y Z : Direction (mult μ Ω) h} (hy : ordinary Y) (hz : ordinary Z) :
    Commute Y.op Z.op := by
  rcases hy with hy | ⟨x,hx⟩
  · rw [hy]; exact Commute.one_left _
  rcases hz with hz | ⟨y,hy⟩
  · rw [hz]; exact Commute.one_right _
  rw [hx,hy]
  exact Concrete.commute_D μ Ω x y h

theorem ordinary_D {Y : Direction (mult μ Ω) h} {T : Diff (mult μ Ω)}
    (hy : ordinary Y) (ht : ∃ t : X, T = coord μ Ω t) :
    Commute Y.op (D T h) := by
  obtain ⟨t,rfl⟩ := ht
  rcases hy with hy | ⟨x,hx⟩
  · rw [hy]; exact Commute.one_left _
  rw [hx]
  exact Concrete.commute_D μ Ω x t h

variable [DecidableEq ι] {a : Coordinates ι (mult μ Ω)} {T : Diff (mult μ Ω)}
    {S : Direction (mult μ Ω) h} {Z : ι → Direction (mult μ Ω) h}
    {z : κ → Term T h} {b g : ι → Coef X} {d : ι → κ → ℝ}

structure RowAxes (a : Coordinates ι (mult μ Ω)) (T : Diff (mult μ Ω))
    (S : Direction (mult μ Ω) h) (Z : ι → Direction (mult μ Ω) h) (z : κ → Term T h) : Prop where
  real : ∀ j, ∃ x : X, a.U j = coord μ Ω x
  imag : ∀ j, ∃ x : X, a.V j = coord μ Ω x
  radial : ∃ t : X, T = coord μ Ω t
  first : ordinary S
  transverse : ∀ j, ordinary (Z j)
  factor : ∀ i, ordinary (z i).X

structure RowBounds (a : Coordinates ι (mult μ Ω)) (S : Direction (mult μ Ω) h)
    (Z : ι → Direction (mult μ Ω) h) (z : κ → Term T h)
    (b g : ι → Coef X) (ρ : ℝ) (d : ι → κ → ℝ) : Prop where
  pos : 0 ≤ ρ
  bs : ∀ k, sizeOn Ω (S.d (b k)) ρ
  bz : ∀ k j, sizeOn Ω ((Z j).d (b k)) ρ
  coord : ∀ j, sizeOn Ω (a.Bstar j) 1
  gs : ∀ k, vanishesOn Ω (S.d (g k))
  gz : ∀ k j, vanishesOn Ω ((Z j).d (g k))
  gt : ∀ k, vanishesOn Ω (T.d (g k))
  gx : ∀ k i, vanishesOn Ω ((z i).X.d (g k))
  jets : ∀ k i, ∀ r ≤ (z i).n, sizeOn Ω ((T.d ^ r) (b k)) ρ
  mixed : ∀ k i, ∀ r ≤ (z i).n, sizeOn Ω ((T.d ^ r) ((z i).X.d (b k))) ρ
  coeff : ∀ i, sizeOn Ω (z i).a (z i).c
  dpos : ∀ k i, 0 ≤ d k i
  bar : ∀ k i, sizeOn Ω ((a.bar k).d (z i).a) (d k i)

theorem RowAxes.commD (p : RowAxes a T S Z z) (k : ι) {T' : Diff (mult μ Ω)}
    (ht : ∃ t : X, T' = coord μ Ω t) :
    Commute (a.bar k).op (D T' h) := by
  obtain ⟨u, hu⟩ := p.real k
  obtain ⟨v, hv⟩ := p.imag k
  obtain ⟨t, rfl⟩ := ht
  have he : (a.bar k).compatible (coord μ Ω t) := by
    rw [Coordinates.bar, hu, hv]
    exact (Concrete.compatible μ Ω u t).mix_left (Concrete.compatible μ Ω v t) _ _
  exact (show Commute (a.bar k).op (coord μ Ω t).op from LinearMap.ext he.2).smul_right _

theorem RowAxes.commX (p : RowAxes a T S Z z) (k : ι) {Y : Direction (mult μ Ω) h}
    (hy : ordinary Y) :
    Commute (a.bar k).op Y.op := by
  rcases hy with hy | ⟨x,hx⟩
  · rw [hy]; exact Commute.one_right _
  rw [hx]
  exact p.commD k ⟨x,rfl⟩

theorem row_data [Fintype ι] [Fintype κ] (p : RowAxes a T S Z z)
    (q : RowBounds a S Z z b g ρ d) (hw : ‖w‖ ≤ B)
    (hi : ∀ i, Samples (D T h) w (z i).n B)
    (hj : ∀ i, Samples (D T h) ((z i).X.op w) (z i).n B) :
    CRRows a S Z z b g w ρ B d := by
  refine ⟨q.pos,hw,fun k => bound_mult (q.bs k),fun k j => bound_mult (q.bz k j),
    fun j => bound_mult (q.coord j),fun k => p.commX k p.first,
    fun k j => p.commX k (p.transverse j),fun k => frozen_comm S (q.gs k),
    fun k j => frozen_comm (Z j) (q.gz k j),?_⟩
  intro k i
  exact ⟨(p.commX k (p.factor i)).mul_right ((p.commD k p.radial).pow_right _),
    (frozen_comm _ (q.gx k i)).mul_right ((radial_frozen_comm T h (q.gt k)).pow_right _),
    fun r hr => bound_mult (q.jets k i r hr),
    fun r hr => bound_mult (q.mixed k i r hr),bound_mult (q.coeff i),
    q.dpos k i,bound_mult (q.bar k i),hi i,hj i⟩

end
end OnePatch.Physical
