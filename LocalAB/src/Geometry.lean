import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Normed.Module.FiniteDimension
open Filter Set Topology
open scoped RealInnerProductSpace

/-!
Coordinate lemmas for exterior contact. A field is a function on a product
of base and velocity coordinates. The family P models smooth polynomial
fields, including the singleton zero family in rank zero. The hypotheses
record each geometric property used. No manifold or geodesic construction
is implicit in these definitions.
-/

namespace OnePatch.Geometry
noncomputable section

section Germs
variable {B V : Type*} [TopologicalSpace B] [TopologicalSpace V]
  {P : Set (B × V → ℝ)} {w a b : B × V → ℝ}

/-- Equality on a nonempty angular open set implies equality on that fibre. -/
def FibreUnique (P : Set (B × V → ℝ)) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ (x : B) (v : V),
    (∀ᶠ z in 𝓝 v, a (x,z) = b (x,z)) → ∀ z, a (x,z) = b (x,z)

/-- A product germ represented by a single admissible field. -/
def Regular (P : Set (B × V → ℝ)) (w : B × V → ℝ) (p : B × V) : Prop :=
  ∃ a ∈ P, w =ᶠ[𝓝 p] a

theorem regular_open : IsOpen {p | Regular P w p} := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨a, ha, h⟩
  exact h.eventuallyEq_nhds.mono fun _ hq => ⟨a, ha, hq⟩

theorem FibreUnique.change_velocity (hP : FibreUnique P) (ha : a ∈ P) (hb : b ∈ P)
    {x : B} {v : V} (h : a =ᶠ[𝓝 (x,v)] b) (u : V) : a =ᶠ[𝓝 (x,u)] b := by
  rw [nhds_prod_eq, EventuallyEq, eventually_prod_iff] at h ⊢
  obtain ⟨s, hs, t, ht, h⟩ := h
  refine ⟨s, hs, fun _ => True, Eventually.of_forall fun _ => trivial, ?_⟩
  intro y hy z _
  exact hP _ ha _ hb y v (ht.mono fun _ hz => h hy hz) z

/-- One field works on any connected set of regular velocities in the
same fibre. Agreement remains an equality of full product germs. -/
theorem FibreUnique.glue (hP : FibreUnique P) {x : B} {S : Set V}
    (hc : IsPreconnected S) (hr : ∀ v ∈ S, Regular P w (x,v))
    {v : V} (hv : v ∈ S) (ha : a ∈ P) (h : w =ᶠ[𝓝 (x,v)] a) :
    ∀ u ∈ S, w =ᶠ[𝓝 (x,u)] a := by
  let U := {z : V | w =ᶠ[𝓝 (x,z)] a}
  have hU : IsOpen U :=
    isOpen_setOf_eventually_nhds.preimage (continuous_const.prodMk continuous_id)
  suffices S ⊆ U by exact fun _ hu => this hu
  refine hc.subset_of_closure_inter_subset hU ⟨v,hv,h⟩ ?_
  rintro u ⟨hu, hus⟩
  obtain ⟨b,hb,hbu⟩ := hr u hus
  have hj : ContinuousAt (fun z => (x,z)) u :=
    continuousAt_const.prodMk continuousAt_id
  obtain ⟨z,hza,hzb⟩ := ((mem_closure_iff_frequently.mp hu).and_eventually
    (hj.tendsto.eventually hbu.eventuallyEq_nhds)).exists
  exact hbu.trans (hP.change_velocity hb ha (hzb.symm.trans hza) u)

/-- End of the global argument. In the application proj projects onto the
polynomial space and projw = 0 fibrewise. Only the action on the range is used here. -/
theorem normalized_zero [ConnectedSpace V] (hP : FibreUnique P)
    (hr : ∀ p, Regular P w p) (proj : (V → ℝ) → (V → ℝ))
    (hfix : ∀ a ∈ P, ∀ x, proj (fun v => a (x,v)) = (fun v => a (x,v)))
    (hnorm : ∀ x, proj (fun v => w (x,v)) = 0) : w = 0 := by
  funext p
  obtain ⟨a,ha,h⟩ := hr p
  have he : (fun v => w (p.1,v)) = (fun v => a (p.1,v)) := by
    funext v
    exact (hP.glue isPreconnected_univ (fun z _ => hr (p.1,z)) (mem_univ p.2) ha h
      v (mem_univ _)).eq_of_nhds
  have hh := hnorm p.1
  rw [he, hfix _ ha] at hh
  exact congrFun (he.trans hh) p.2

end Germs

section Directions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A short ray in a direction with positive first variation stays on
the positive side, uniformly as its starting point varies. -/
theorem strict_increase {φ : E → ℝ} {p d : E} {L : E →L[ℝ] ℝ}
    (h : HasStrictFDerivAt φ L p) (hd : 0 < L d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in 𝓝 p, ∀ r ∈ Ioc (0 : ℝ) δ, φ q < φ (q + r • d) := by
  have hd' : d ≠ 0 := by
    rintro rfl
    simp at hd
  have hn := norm_pos_iff.mpr hd'
  let c := (L d / 2) / ‖d‖
  have hc : 0 < c := div_pos (half_pos hd) hn
  have hh : Tendsto (fun a : E × ℝ => (a.1 + a.2 • d, a.1)) (𝓝 (p,0)) (𝓝 (p,p)) := by
    have hh' : Continuous (fun a : E × ℝ => (a.1 + a.2 • d, a.1)) :=
      (continuous_fst.add (continuous_snd.smul continuous_const)).prodMk continuous_fst
    simpa using hh'.continuousAt (x := (p,0)) |>.tendsto
  have h₁ := hh.eventually (h.isLittleO.def hc)
  rw [nhds_prod_eq, eventually_prod_iff] at h₁
  obtain ⟨s,hs,t,ht,h₁⟩ := h₁
  obtain ⟨ε,hε,hε'⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨ε/2, half_pos hε, hs.mono ?_⟩
  intro q hq r hr
  have ht' : t r := hε' (by rw [Real.dist_eq,sub_zero,abs_of_pos hr.1]
                            exact hr.2.trans_lt (half_lt_self hε))
  have h₂ := h₁ hq ht'
  simp only [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr.1] at h₂
  have he : c * (r * ‖d‖) = r * (L d / 2) := by
    rw [mul_left_comm, show c * ‖d‖ = L d / 2 from div_mul_cancel₀ _ hn.ne']
  rw [he, abs_le] at h₂
  linarith [h₂.1, mul_pos hr.1 hd]

end Directions

section Transport
variable {B V : Type*} [TopologicalSpace B] [TopologicalSpace V]
  {P : Set (B × V → ℝ)} {w a : B × V → ℝ}
  {γ : ℝ → B × V} {t : ℝ}

/-- Local transport data at time t. X is a local operator. The images of
w and of admissible fields are fibrewise unique (polynomial sources).
The maps ψ are local trajectories starting at time t. -/
structure TransportAt (P : Set (B × V → ℝ)) (w : B × V → ℝ)
    (γ : ℝ → B × V) (t : ℝ) where
  X : (B × V → ℝ) → B × V → ℝ
  locality : ∀ a ∈ P, ∀ p, (w =ᶠ[𝓝 p] a) → X w p = X a p
  source : FibreUnique (X '' (insert w P))
  ψ : ℝ → B × V → B × V
  start : ψ t = id
  centre : ∀ᶠ u in 𝓝 t, ψ u (γ t) = γ u
  joint : ContinuousAt (fun z : ℝ × (B × V) => ψ z.1 z.2) (t,γ t)
  slice : ∀ᶠ u in 𝓝 t, ContinuousAt (ψ u) (γ t)
  equation : ∀ a ∈ insert w P, ∀ᶠ z : ℝ × (B × V) in 𝓝 (t,γ t),
    HasDerivAt (fun u => a (ψ u z.2)) (X a (ψ z.1 z.2)) z.1

/-- Polynomial agreement at another velocity gives a common transport
equation near the marked point. Hence a regular nearby time represented
by this same field propagates back to the marked time. -/
theorem TransportAt.propagate (T : TransportAt P w γ t)
    (ha : a ∈ P) {v : V} (hv : w =ᶠ[𝓝 ((γ t).1,v)] a) :
    ∀ᶠ u in 𝓝 t, (w =ᶠ[𝓝 (γ u)] a) → w =ᶠ[𝓝 (γ t)] a := by
  have hx : T.X w =ᶠ[𝓝 ((γ t).1,v)] T.X a :=
    hv.eventuallyEq_nhds.mono fun p h => T.locality a ha p h
  have hy : T.X w =ᶠ[𝓝 (γ t)] T.X a :=
    T.source.change_velocity (mem_image_of_mem _ (mem_insert _ _))
      (mem_image_of_mem _ (mem_insert_of_mem _ ha)) hx (γ t).2
  let D := fun p => w p - a p
  have hD : ∀ᶠ z : ℝ × (B × V) in 𝓝 (t,γ t),
      HasDerivAt (fun u => D (T.ψ u z.2)) 0 z.1 := by
    have hy' : T.X w =ᶠ[𝓝 (T.ψ t (γ t))] T.X a := by rw [T.start]; exact hy
    filter_upwards [T.equation w (mem_insert _ _), T.equation a (mem_insert_of_mem _ ha),
        T.joint.tendsto.eventually hy'] with z hw ha' hz
    simpa only [D, hz, sub_self] using hw.sub ha'
  rw [nhds_prod_eq, eventually_prod_iff] at hD
  obtain ⟨s,hs,r,hr,hD⟩ := hD
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hs
  have ht : t ∈ Metric.ball t δ := Metric.mem_ball_self hδ
  filter_upwards [Metric.ball_mem_nhds t hδ, T.centre, T.slice] with u hu huγ hcu
  intro h
  rw [← huγ] at h
  filter_upwards [hr, hcu.tendsto.eventually h] with q hq hwu
  have hd : ∀ x ∈ Metric.ball t δ, HasDerivAt (fun s => D (T.ψ s q)) 0 x :=
    fun _ hx => hD (hδ' hx) hq
  have he := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball t δ).isPreconnected (f := fun s => D (T.ψ s q))
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) ht hu
  simpa only [D, T.start, id_eq, hwu, sub_self, sub_eq_zero] using he

end Transport

section Propagation
variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : Set (B × V → ℝ)} {w : B × V → ℝ}
  {γ : ℝ → B × V} {φ : B × V → ℝ} {t : ℝ}

/-- At a noncharacteristic time, a single short angular segment
connects nearby regular lifted points to a common polynomial germ.
There is no assumption that regularity is closed along the chord. -/
theorem regular_of_frequently_regular (hP : FibreUnique P)
    (T : TransportAt P w γ t) (hc : ContinuousAt γ t)
    (hz : ∀ᶠ u in 𝓝 t, φ (γ u) = 0)
    (hside : ∀ᶠ p in 𝓝 (γ t), 0 < φ p → Regular P w p)
    {L : (B × V) →L[ℝ] ℝ} (hL : HasStrictFDerivAt φ L (γ t))
    {d : V} (hd : 0 < L (0,d))
    (hf : ∃ᶠ u in 𝓝 t, Regular P w (γ u)) : Regular P w (γ t) := by
  let Z (u r : ℝ) := γ u + r • ((0,d) : B × V)
  have hj : Tendsto (fun z : ℝ × ℝ => Z z.1 z.2) (𝓝 (t,0)) (𝓝 (γ t)) := by
    have hh : ContinuousAt (fun z : ℝ × ℝ => Z z.1 z.2) (t,0) :=
      (hc.comp continuousAt_fst).add (continuousAt_snd.smul continuousAt_const)
    simpa only [Z,zero_smul,add_zero] using hh.tendsto
  obtain ⟨δ,hδ,hδ'⟩ := strict_increase hL hd
  have hs := hj.eventually hside
  rw [nhds_prod_eq, eventually_prod_iff] at hs
  obtain ⟨U,hU,W,hW,hreg⟩ := hs
  obtain ⟨ε,hε,hε'⟩ := Metric.eventually_nhds_iff.mp hW
  let c := min δ (ε/2)
  have hcp : 0 < c := lt_min hδ (half_pos hε)
  have hm : ∀ᶠ u in 𝓝 t, ∀ r ∈ Ioc (0 : ℝ) c, Regular P w (Z u r) := by
    filter_upwards [hU,hz,hc.tendsto.eventually hδ'] with u hu hu0 hur
    intro r hr
    have hw : W r := hε' (by
      rw [Real.dist_eq,sub_zero,abs_of_pos hr.1]
      exact (hr.2.trans (min_le_right _ _)).trans_lt (half_lt_self hε))
    exact hreg hu hw (hu0 ▸ hur r ⟨hr.1,hr.2.trans (min_le_left _ _)⟩)
  obtain ⟨a,ha,hca⟩ := hm.self_of_nhds c ⟨hcp,le_rfl⟩
  have hZ (u r : ℝ) : Z u r = ((γ u).1, (γ u).2 + r • d) := by
    apply Prod.ext <;> simp [Z]
  have htr := T.propagate ha (hZ t c ▸ hca : w =ᶠ[𝓝 ((γ t).1, (γ t).2 + c • d)] a)
  have hzcont : ContinuousAt (fun u => Z u c) t := hc.add continuousAt_const
  obtain ⟨u, hr, hu, hprop, ha'⟩ := (hf.and_eventually
    (hm.and (htr.and (hzcont.tendsto.eventually hca.eventuallyEq_nhds)))).exists
  refine ⟨a,ha,hprop ?_⟩
  let f := fun r : ℝ => (γ u).2 + r • d
  have hfc : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hfr : ∀ z ∈ f '' Icc 0 c, Regular P w ((γ u).1,z) := by
    rintro _ ⟨r,⟨hr0,hrc⟩,rfl⟩
    rcases hr0.eq_or_lt with rfl | hrp
    · simpa [f] using hr
    · simpa [hZ,f] using hu r ⟨hrp,hrc⟩
  have hca' : w =ᶠ[𝓝 ((γ u).1,f c)] a := by simpa [hZ,f] using ha'
  exact hP.glue (isPreconnected_Icc.image f hfc.continuousOn) hfr
    (mem_image_of_mem f (right_mem_Icc.mpr hcp.le)) ha hca' (γ u).2
    ⟨0,left_mem_Icc.mpr hcp.le,by simp [f]⟩

end Propagation

section Contact
variable {B V H : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Two vertical images in chord coordinates have trivial intersection
and each vertical differential is injective. Geometrically, a common
image determines a normal Jacobi field vanishing at both times. -/
def Transverse (D E : (B × V) →L[ℝ] H) : Prop :=
  ∀ v w : V, D (0,v) = E (0,w) → v = 0 ∧ w = 0

theorem Transverse.covector [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
    {D E : (B × V) →L[ℝ] H} (h : Transverse D E)
    (hdim : Module.finrank ℝ H = Module.finrank ℝ V + Module.finrank ℝ V)
    {ℓ : H →L[ℝ] ℝ}
    (hD : ∀ v, ℓ (D (0,v)) = 0) (hE : ∀ v, ℓ (E (0,v)) = 0) : ℓ = 0 := by
  let A := ContinuousLinearMap.inr ℝ B V
  let F := (D.comp A).toLinearMap.coprod (-(E.comp A).toLinearMap)
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨v,w⟩ hvw
    change D (0,v) + -E (0,w) = 0 at hvw
    obtain ⟨rfl,rfl⟩ := h v w (sub_eq_zero.mp (by rwa [sub_eq_add_neg]))
    rfl
  have he : Module.finrank ℝ (V × V) = Module.finrank ℝ H :=
    (Module.finrank_prod).trans hdim.symm
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hinj
  ext y
  obtain ⟨⟨v,w⟩,rfl⟩ := hsurj y
  change ℓ (D (0,v) + -E (0,w)) = 0
  rw [map_add,map_neg,hD,hE,neg_zero,add_zero]

/-- F is the compact set of irregular times on the marked lift. It
lies in the interior of the chord, so only a local identification of
F with the set of irregular times is needed. D models dκ. -/
structure ContactData (P : Set (B × V → ℝ)) (w : B × V → ℝ)
    (γ : ℝ → B × V) (φ : B × V → ℝ) (F : Set ℝ)
    (D : ℝ → (B × V) →L[ℝ] H) (ℓ : H →L[ℝ] ℝ) where
  unique : FibreUnique P
  compact : IsCompact F
  irregular : ∀ t ∈ F, ∀ᶠ u in 𝓝 t, u ∈ F ↔ ¬Regular P w (γ u)
  motion : ∀ t ∈ F, TransportAt P w γ t
  curve : ∀ t ∈ F, ContinuousAt γ t
  zero : ∀ t ∈ F, ∀ᶠ u in 𝓝 t, φ (γ u) = 0
  positive : ∀ t ∈ F, ∀ᶠ p in 𝓝 (γ t), 0 < φ p → Regular P w p
  support : ∀ t ∈ F, HasStrictFDerivAt φ (ℓ.comp (D t)) (γ t)
  nonzero : ℓ ≠ 0
  dim : Module.finrank ℝ H = Module.finrank ℝ V + Module.finrank ℝ V
  disconjugate : ∀ t ∈ F, ∀ u ∈ F, t ≠ u → Transverse (D t) (D u)

variable {P : Set (B × V → ℝ)} {w : B × V → ℝ} {γ : ℝ → B × V}
    {φ : B × V → ℝ} {F : Set ℝ} {D : ℝ → (B × V) →L[ℝ] H} {ℓ : H →L[ℝ] ℝ}

theorem ContactData.vertical_zero (C : ContactData P w γ φ F D ℓ) {t : ℝ}
    (ht : t ∈ F) (hf : ∃ᶠ u in 𝓝 t, u ∉ F) : ∀ v : V, ℓ (D t (0,v)) = 0 := by
  have hirr := (C.irregular t ht).self_of_nhds.mp ht
  have hr : ∃ᶠ u in 𝓝 t, Regular P w (γ u) :=
    (hf.and_eventually (C.irregular t ht)).mono fun _ h =>
      Classical.byContradiction fun hn => h.1 (h.2.mpr hn)
  have hle (v : V) : ℓ (D t (0,v)) ≤ 0 :=
    le_of_not_gt fun hp => hirr (regular_of_frequently_regular C.unique
      (C.motion t ht) (C.curve t ht) (C.zero t ht) (C.positive t ht)
      (C.support t ht) (d := v) hp hr)
  intro v
  have hm := hle (-v)
  rw [show ((0,-v) : B × V) = -(0,v) by simp, map_neg, map_neg] at hm
  exact le_antisymm (hle v) (neg_nonpos.mp hm)

/-- Apply local propagation only at the first and last irregular times.
Transversality forces them to coincide, without a Jacobi ODE for the
vertical gradient. -/
theorem ContactData.single [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
    (C : ContactData P w γ φ F D ℓ) (hne : F.Nonempty) :
    ∃ t ∈ F, F = {t} ∧ (∀ v : V, ℓ (D t (0,v)) = 0) ∧
      (∀ᶠ u in 𝓝 t, u ≠ t → Regular P w (γ u)) := by
  obtain ⟨a,ha,hmin⟩ := C.compact.exists_isMinOn hne (continuousOn_id (α := ℝ))
  obtain ⟨b,hb,hmax⟩ := C.compact.exists_isMaxOn hne (continuousOn_id (α := ℝ))
  have h₁ := C.vertical_zero ha ((frequently_lt_nhds a).mono fun _ hu h =>
    not_le_of_gt hu (hmin h))
  have h₂ := C.vertical_zero hb ((frequently_gt_nhds b).mono fun _ hu h =>
    not_le_of_gt hu (hmax h))
  have he : a = b := Classical.byContradiction fun h =>
    C.nonzero ((C.disconjugate a ha b hb h).covector C.dim h₁ h₂)
  subst b
  have hs : F = {a} := by
    ext x
    exact ⟨fun hx => show x = a from le_antisymm (hmax hx) (hmin hx),
      fun hx => (mem_singleton_iff.mp hx).symm ▸ ha⟩
  refine ⟨a,ha,hs,h₁,?_⟩
  filter_upwards [C.irregular a ha] with u hu
  intro hne'
  exact Classical.byContradiction fun h => hne' (hs ▸ hu.mpr h : u ∈ ({a} : Set ℝ))

open scoped ContDiff

/-- A constant angular section in local coordinates supplies the side
function. No critical-value Hessian or maximizing section is needed. -/
theorem ContactData.marked [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
    (C : ContactData P w γ φ F D ℓ) (hne : F.Nonempty)
    (hsm : ∀ t ∈ F, ∀ᶠ p in 𝓝 (γ t), ContDiffAt ℝ ∞ φ p)
    (hsub : ∀ t ∈ F, Function.Surjective (D t))
    (η : ℝ → B × V) (hlift : ∀ t ∈ F, HasDerivAt γ (η t) t) :
    ∃ t ∈ F, F = {t} ∧ ¬ Regular P w (γ t) ∧
      (∀ᶠ u in 𝓝 t, u ≠ t → Regular P w (γ u)) ∧
      ∃ s : B → ℝ, (∀ᶠ x in 𝓝 (γ t).1, ContDiffAt ℝ ∞ s x) ∧ s (γ t).1 = 0 ∧
        fderiv ℝ s (γ t).1 ≠ 0 ∧ fderiv ℝ s (γ t).1 (η t).1 = 0 ∧
        (∀ᶠ x in 𝓝 (γ t).1, s x < 0 → Regular P w (x,(γ t).2)) := by
  obtain ⟨t,ht,hF,hvert,hreg⟩ := C.single hne
  let j (x : B) := (x,(γ t).2)
  let L := ℓ.comp (D t)
  have hφ : HasFDerivAt φ L (γ t) := (C.support t ht).hasFDerivAt
  have hj : HasFDerivAt j (ContinuousLinearMap.inl ℝ B V) (γ t).1 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have hd := ((show HasFDerivAt φ L (j (γ t).1) from hφ).comp (γ t).1 hj).neg
  simp only [Function.comp_apply] at hd
  have hz (p : B × V) : L p = L (p.1,0) := by
    conv_lhs => rw [show p = (p.1,0) + (0,p.2) by apply Prod.ext <;> simp]
    rw [map_add, show L (0,p.2) = 0 from hvert _, add_zero]
  have hcurve : L (η t) = 0 := by
    have hh : (φ ∘ γ) =ᶠ[𝓝 t] (fun _ => 0) := C.zero t ht
    exact (hφ.comp_hasDerivAt t (hlift t ht)).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hh)
  refine ⟨t,ht,hF,(C.irregular t ht).self_of_nhds.mp ht,hreg,fun x => -φ (j x),
    ?_,?_,?_,?_,?_⟩
  · filter_upwards [hj.continuousAt.tendsto.eventually (hsm t ht)] with x hx
    have hc : ContDiffAt ℝ ∞ j x := contDiffAt_id.prodMk contDiffAt_const
    exact (hx.comp _ hc).neg
  · exact neg_eq_zero.mpr (C.zero t ht).self_of_nhds
  · rw [hd.fderiv]
    intro h
    apply C.nonzero
    ext y
    obtain ⟨p,rfl⟩ := hsub t ht y
    change L p = 0
    rw [hz]
    exact neg_eq_zero.mp (DFunLike.congr_fun h p.1)
  · rw [hd.fderiv]
    change -L ((η t).1,0) = 0
    rw [← hz, hcurve, neg_zero]
  · filter_upwards [hj.continuousAt.tendsto.eventually (C.positive t ht)] with x hx
    exact fun h => hx (neg_lt_zero.mp h)

end Contact

section Ball
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Euclidean exterior ball in a chord chart, using squared distance.
The compact set may be a compact local piece of the projected set. -/
theorem exterior_ball {K : Set H} (hK : IsCompact K) (hne : K.Nonempty)
    {y : H} (hy : y ∉ K) :
    ∃ q ∈ K, ∃ β : H → ℝ, ∃ ℓ : H →L[ℝ] ℝ,
      β q = 0 ∧ (∀ x ∈ K, β x ≤ 0) ∧ ℓ ≠ 0 ∧ HasStrictFDerivAt β ℓ q ∧
      (∀ x, 0 < β x ↔ dist x y < dist q y) := by
  obtain ⟨q,hq,hmin⟩ := hK.exists_isMinOn hne
    ((continuous_id.dist (continuous_const (y := y))).continuousOn)
  have hne' : q ≠ y := fun h => hy (h ▸ hq)
  let β (x : H) := ⟪q-y,q-y⟫ - ⟪x-y,x-y⟫
  have hiff (x : H) : 0 < β x ↔ dist x y < dist q y := by
    simp only [β, real_inner_self_eq_norm_sq, dist_eq_norm, sub_pos]
    exact sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)
  have h : HasStrictFDerivAt (fun x : H => x-y) (ContinuousLinearMap.id ℝ H) q :=
    (hasStrictFDerivAt_id q).sub_const y
  have hd := (((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := H)).hasStrictFDerivAt
    (q-y,q-y)).comp q (h.prodMk h)).const_sub ⟪q-y,q-y⟫
  refine ⟨q,hq,β,_,sub_self _,fun x hx => le_of_not_gt fun hp =>
    (not_lt_of_ge (hmin hx)) ((hiff x).mp hp),?_,hd,hiff⟩
  intro he
  have hh := DFunLike.congr_fun he (q-y)
  change -(⟪q-y,q-y⟫ + ⟪q-y,q-y⟫) = 0 at hh
  have hp : 0 < ⟪q-y,q-y⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr hne')
  linarith

end Ball

section Interpolation
open scoped ContDiff
variable {V W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {A : Set V} {E : V → W →ₗ[ℝ] ℝ}

/-- A separating family of samples contains a finite subfamily admitting
a continuous linear coefficient reconstruction. This also works when W
is the zero space. Minimize the dimension of the sampling kernel. -/
theorem finite_markers (hE : ∀ b : W, (∀ v ∈ A, E v b = 0) → b = 0) :
    ∃ s : Finset A, ∃ L : (s → ℝ) →L[ℝ] W,
      ∀ b, L (fun i => E i.val.val b) = b := by
  classical
  let f (s : Finset A) : W →ₗ[ℝ] (s → ℝ) := LinearMap.pi (fun i => E i.val.val)
  let d (s : Finset A) := Module.finrank ℝ (LinearMap.ker (f s))
  have hmin : ∃ n : ℕ, ∃ s, d s = n := ⟨d ∅,∅,rfl⟩
  obtain ⟨s,hs⟩ := Nat.find_spec hmin
  suffices LinearMap.ker (f s) = ⊥ by
    obtain ⟨L,hL⟩ := (f s).exists_leftInverse_of_injective this
    exact ⟨s,L.toContinuousLinearMap,fun b => DFunLike.congr_fun hL b⟩
  rw [LinearMap.ker_eq_bot']
  intro b hb
  apply hE b
  intro v hv
  let u : A := ⟨v,hv⟩
  let t := insert u s
  have hle : LinearMap.ker (f t) ≤ LinearMap.ker (f s) := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    funext i
    exact congrFun hc ⟨i.val, Finset.mem_insert_of_mem i.property⟩
  have hd : d s ≤ d t := hs ▸ Nat.find_min' hmin (show ∃ r, d r = d t from ⟨t,rfl⟩)
  have he := Submodule.eq_of_le_of_finrank_le hle hd
  have ht : b ∈ LinearMap.ker (f t) := he.symm ▸ (LinearMap.mem_ker.mpr hb)
  exact congrFun (LinearMap.mem_ker.mp ht) ⟨u, Finset.mem_insert_self _ _⟩

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace V]
  {P : Set (B × V → ℝ)} {w : B × V → ℝ}
  {p : B} {v₀ : V} {s : B → ℝ}

/-- Reconstruction in the last step. The hypothesis 'identity' is the
angular identity principle on the chosen patch A. The output gives
smooth coefficients through the contact, without choosing a smoothly
varying family of the witnesses to regularity. -/
theorem interpolate_side
    (hE : ∀ b : W, (∀ v ∈ A, E v b = 0) → b = 0)
    (repr : ∀ a ∈ P, ∀ x, ∃ b, ∀ v, a (x,v) = E v b)
    (smooth : ∀ v ∈ A, ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ (fun x => w (x,v)) y)
    (identity : ∀ᶠ x in 𝓝 p, ∀ b, (∀ᶠ v in 𝓝 v₀, w (x,v) = E v b) →
      ∀ v ∈ A, w (x,v) = E v b)
    (side : ∀ᶠ x in 𝓝 p, s x < 0 → Regular P w (x,v₀)) :
    ∃ a : B → W, (∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ a x) ∧
      (∀ᶠ x in 𝓝 p, s x < 0 → ∀ v ∈ A, w (x,v) - E v (a x) = 0) := by
  obtain ⟨I,L,hL⟩ := finite_markers hE
  let data (x : B) (i : I) := w (x,i.val.val)
  have hm : ∀ᶠ y in 𝓝 p, ∀ i : I, ContDiffAt ℝ ∞ (fun x => data x i) y :=
    eventually_all.mpr fun i => smooth i.val.val i.val.property
  refine ⟨L ∘ data, hm.mono (fun x h => L.contDiff.contDiffAt.comp x
    (contDiffAt_pi.mpr h)), ?_⟩
  filter_upwards [identity,side] with x hx hreg
  intro hs v hv
  obtain ⟨a,ha,h⟩ := hreg hs
  obtain ⟨b,hb⟩ := repr _ ha x
  have hj : ContinuousAt (fun z => (x,z)) v₀ := continuousAt_const.prodMk continuousAt_id
  have he := hx b ((hj.tendsto.eventually h).mono fun z hz => hz.trans (hb z))
  have he' : data x = (fun i : I => E i.val.val b) :=
    funext fun i => he _ i.val.property
  rw [Function.comp_apply, he', hL, he _ hv, sub_self]

end Interpolation
end
end OnePatch.Geometry

#print axioms OnePatch.Geometry.normalized_zero
#print axioms OnePatch.Geometry.ContactData.marked
#print axioms OnePatch.Geometry.exterior_ball
#print axioms OnePatch.Geometry.interpolate_side
