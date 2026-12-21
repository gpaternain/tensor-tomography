import RealTransport
import CentreMass
import BaseScale

/-! The rank-two equation in the affine chart (1,t,b) follows from the
homogeneous equation on the positive real cone. In particular the scalar
coefficient is the first component of the acceleration, with positive sign. -/
namespace OnePatch.Physical.Geometry.Contour
open Frequency Set Filter Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {J : Type*} [Fintype J] {spray : J → Monomial (Site V)} {O : Set (Site V)}
  {F : Space V → ℝ × V → ℂ}

/-- Coordinates are (s,y,z) on the base and on the full velocity space.
The input germ has slopes (s/y,z/y). -/
def coneLift (F : Space V → ℝ × V → ℂ) (p : Space V × Space V) :=
  Laurent.extend 2 (F p.1) p.2.2.1 (p.2.1,p.2.2.2)

def affineLift (F : Space V → ℝ × V → ℂ) (p : Site V × ℝ) :=
  Laurent.extend 2 (F p.1.1) p.2 (1,p.1.2)

/-- The first velocity component has been divided out. -/
def projectiveField (p : Site V × ℝ) (A : Space V) : Site V × ℝ :=
  (((1,p.2,p.1.2),A.2.2 - A.1 • p.1.2), A.2.1 - A.1 * p.2)

theorem cone_euler {x v : Space V} (hd : DifferentiableAt ℝ (coneLift F) (x,v)) :
    fderiv ℝ (coneLift F) (x,v) (0,v) = coneLift F (x,v) := by
  have he : (fun s : ℝ => coneLift F (x,s • v)) =ᶠ[𝓝 1]
      fun s => s • coneLift F (x,v) := by
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)] with s hs
    have hn : s ≠ 0 := ne_of_gt hs
    change Laurent.extend 2 (F x) (s * v.2.1) (s • (v.1,v.2.2)) = _
    simp [coneLift,Laurent.extend,mul_inv_rev,mul_smul,inv_smul_smul₀ hn,inv_mul_cancel_left₀ hn]
  have hs : HasDerivAt (fun s : ℝ => (x,s • v)) (0,v) 1 := by
    simpa using (hasDerivAt_const (1:ℝ) x).prodMk ((hasDerivAt_id' (1:ℝ)).smul_const v)
  have hg : HasDerivAt (fun s : ℝ => s • coneLift F (x,v)) (coneLift F (x,v)) 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const (coneLift F (x,v))
  have hd' : DifferentiableAt ℝ (coneLift F) (x,(1:ℝ) • v) := by simpa
  have h := hd'.hasFDerivAt.comp_hasDerivAt 1 hs
  rw [one_smul] at h
  exact h.unique (hg.congr_of_eventuallyEq he)

theorem projective_chain_rule {x : Space V} {b : V} {t : ℝ}
    (hd : DifferentiableAt ℝ (coneLift F) (x,1,t,b)) (A : Space V) :
    fderiv ℝ (affineLift F) ((x,b),t) (projectiveField ((x,b),t) A) +
        (A.1:ℂ) * affineLift F ((x,b),t) =
      fderiv ℝ (coneLift F) (x,1,t,b) ((1,t,b),A) := by
  let p : Site V × ℝ := ((x,b),t)
  let L : Site V × ℝ → Space V × Space V :=
    fun y => (y.1.1,(0,y.2,y.1.2))
  let hs := hasFDerivAt_id (𝕜 := ℝ) p
  have e := (hd.hasFDerivAt.comp p (hs.fst.fst.prodMk
    ((hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) p).prodMk (hs.snd.prodMk hs.fst.snd)))).fderiv
  have de (w : Site V × ℝ) : fderiv ℝ (affineLift F) p w =
      fderiv ℝ (coneLift F) (x,1,t,b) (L w) := DFunLike.congr_fun e w
  have split : ((1,t,b),A) = L (projectiveField p A) +
      A.1 • ((0,(1,t,b)) : Space V × Space V) := by
    ext <;> simp [projectiveField,L,p]
  rw [de,split,map_add,map_smul,cone_euler hd,Complex.real_smul]
  rfl

theorem quadratic_slope (B : Space V →ₗ[ℝ] Space V →ₗ[ℝ] ℂ) (b : V) :
    ∃ c : ℕ → ℂ, ∀ t : ℝ, B (1,t,b) (1,t,b) =
      ∑ n ∈ Finset.range 3, (t:ℂ)^((3:ℤ)-1-n) * c n := by
  let u : Space V := (1,0,b)
  let v : Space V := (0,1,0)
  refine ⟨fun n => if n = 0 then B v v else if n = 1 then B v u + B u v else B u u, ?_⟩
  intro t
  have e : ((1,t,b) : Space V) = u + t • v := by ext <;> simp [u,v]
  rw [e]
  norm_num [Finset.sum_range_succ,map_add,map_smul,Complex.real_smul,zpow_ofNat]
  ring

/-- The homogeneous cone equation is needed only along the positive real tail.
The Christoffel field may be completely local. -/
def ConeEquation (O : Set (Site V)) (F : Space V → ℝ × V → ℂ)
    (A : Space V → Space V → Space V)
    (B : Space V → Space V →ₗ[ℝ] Space V →ₗ[ℝ] ℂ) : Prop :=
  ∀ x ∈ O, ∀ᶠ t : ℝ in atTop,
    let v : Space V := (1,t,x.2)
    DifferentiableAt ℝ (coneLift F) (x.1,v) ∧
    fderiv ℝ (coneLift F) (x.1,v) (v,A x.1 v) = B x.1 v v

def ProjectiveCoefficients (spray : J → Monomial (Site V)) (O : Set (Site V))
    (A : Space V → Space V → Space V) : Prop :=
  ∀ x ∈ O, ∀ t : ℝ, let a := A x.1 (1,t,x.2)
    field spray (x,t) = projectiveField (x,t) a ∧ scalar spray (x,t) = (a.1:ℂ)

variable {A : Space V → Space V → Space V}
    {B : Space V → Space V →ₗ[ℝ] Space V →ₗ[ℝ] ℂ}

theorem ProjectiveCoefficients.speed (hp : ProjectiveCoefficients spray O A)
    (ho : IsOpen O) (h0 : 0 ∈ O) (z : ℝ) :
    ∀ᶠ p in 𝓝 ((0 : Site V),z), (field spray p).1.1.1 = 1 := by
  filter_upwards [(ho.prod isOpen_univ).mem_nhds
    (show ((0 : Site V),z) ∈ O ×ˢ (univ : Set ℝ) from ⟨h0,mem_univ _⟩)] with p h
  change (field spray (p.1,p.2)).1.1.1 = 1
  rw [(hp p.1 h.1 p.2).1]
  rfl

theorem RealPDE.of_cone (hp : ProjectiveCoefficients spray O A)
    (hc : ConeEquation O F A B) : RealPDE spray O (affineLift F) := by
  intro x hx
  obtain ⟨c,hc'⟩ := quadratic_slope (B x.1) x.2
  refine ⟨3,c,?_⟩
  filter_upwards [hc x hx] with t h
  rw [(hp x hx t).1,(hp x hx t).2]
  exact (projective_chain_rule h.1 _).trans (h.2.trans (hc' t))

end
end OnePatch.Physical.Geometry.Contour
