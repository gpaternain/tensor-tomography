import KMark
import KTransport
import KPatchRegular
import ChordAssembly

/-! The geometric segment and the velocity chart are independent of rank.
A fixed complement of the kernel of diagonal evaluation supplies the
coefficient space for every lifted ray. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology OnePatch.Boundary OnePatch.Geometry OnePatch.Projection OnePatch.Ray
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 6500

variable {E V G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {κ : E × V → H} {γ : ℝ → E × V} {t : ℝ}
    {c : VelocityChart E V} {k : ℕ} {u : E × V → ℝ}
    {f : E → E [×(k+1)]→L[ℝ] ℝ} {T : FrameTransport c 0}
    {U : Submodule ℝ (E [×k]→L[ℝ] ℝ)}

def FlowAt.tensor_motion [FiniteDimensional ℝ E] (C : FlowAt T κ γ t)
    (hd₀ : Differentiable ℝ u)
    (hu : ∀ z, T.op u z = f z.1 (fun _ => (c.θ z.2).val))
    (hc : ContinuousAt γ t) (hk : ∀ᶠ r in 𝓝 t, κ (γ r) = κ (γ t)) :
    TransportAt (c.tensorFields k) u γ t := by
  classical
  let m := fun z : ℝ × E × V => (C.time z.2 + (z.1-t),κ z.2)
  let φ := C.lift ∘ m
  let ψ := fun s : ℝ => if s = t then id else fun x => φ (s,x)
  have hm : m (t,γ t) = (C.time (γ t),κ (γ t)) := by simp [m]
  have ht : ContinuousAt m (t,γ t) :=
    ((C.clock.continuousAt.comp (f := @Prod.snd ℝ (E × V)) (x := (t,γ t))
      continuousAt_snd).add (continuousAt_fst.sub continuousAt_const)).prodMk
      (C.coord.continuousAt.comp (f := @Prod.snd ℝ (E × V)) (x := (t,γ t)) continuousAt_snd)
  have ht' := ht.tendsto
  rw [hm] at ht'
  have he (s : ℝ) (x : E × V) (hx : C.lift (C.time x,κ x) = x) : ψ s x = φ (s,x) := by
    by_cases h : s = t
    · subst s; simp [ψ,φ,m,hx]
    · simp [ψ,h]
  refine T.tensor_motion hd₀ hu ψ (by simp [ψ]) ?_ ?_ ?_ ?_
  · filter_upwards [C.elapsed,hk,hc.tendsto.eventually C.left] with s hs hs' h
    rw [he s _ C.toTimeChart.base]
    change C.lift (C.time (γ t) + (s-t),κ (γ t)) = γ s
    rw [← hs,← hs']
    exact h
  · have hφ : ContinuousAt φ (t,γ t) :=
      ContinuousAt.comp (f := m) (g := C.lift) (x := (t,γ t))
        (by rw [hm]; exact C.smooth.continuousAt) ht
    exact hφ.congr_of_eventuallyEq (continuousAt_snd.tendsto.eventually C.left |>.mono fun z hz => he z.1 z.2 hz)
  · have h : Tendsto (fun s => (s,γ t)) (𝓝 t) (𝓝 (t,γ t)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [h.eventually (ht'.eventually C.cont)] with s hs
    have hφ : ContinuousAt (fun x => φ (s,x)) (γ t) :=
      hs.comp (f := fun x => (C.time x + (s-t),κ x))
        ((C.clock.continuousAt.add continuousAt_const).prodMk C.coord.continuousAt)
    exact hφ.congr_of_eventuallyEq (C.left.mono fun x hx => he s x hx)
  · filter_upwards [ht'.eventually C.ode,continuousAt_snd.tendsto.eventually C.left]
      with z hz hx
    have hd : HasDerivAt (fun s => C.time z.2 + (s-t)) 1 z.1 :=
      ((hasDerivAt_id' _).sub_const _).const_add _
    have h := hz.scomp z.1 hd
    rw [one_smul] at h
    rw [he z.1 z.2 hx]
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => he s _ hx)

def VelocityChart.tensorEv (c : VelocityChart E V) (U : Submodule ℝ (E [×k]→L[ℝ] ℝ))
    (v : V) : U →ₗ[ℝ] ℝ :=
  (LinearMap.proj (c.θ v) : (Vel E → ℝ) →ₗ[ℝ] ℝ).comp ((traceMap E k).comp U.subtype)

theorem VelocityChart.tensor_separates (c : VelocityChart E V)
    (hU : IsCompl (LinearMap.ker (traceMap E k)) U) (b : U)
    (h : ∀ v, c.tensorEv U v b = 0) : b = 0 := by
  have he : ∀ᶠ z in 𝓝 (c.θ 0), diag b.val z.val = diag (0 : E [×k]→L[ℝ] ℝ) z.val := by
    rw [← c.chart.map_nhds_eq,eventually_map]
    exact Eventually.of_forall h
  have hc := Fibre.determine b.val 0 _ he
  have hker : b.val ∈ LinearMap.ker (traceMap E k) :=
    LinearMap.mem_ker.mpr (funext fun z => congrFun hc z.val)
  exact Subtype.ext (show b.val = 0 from
    (hU.disjoint.le_bot (show b.val ∈ (LinearMap.ker (traceMap E k)) ⊓ U from ⟨hker,b.property⟩)))

theorem VelocityChart.tensor_repr (c : VelocityChart E V)
    (hU : IsCompl (LinearMap.ker (traceMap E k)) U) (g : E × V → ℝ)
    (hg : g ∈ c.tensorFields k) (x : E) :
    ∃ b, ∀ v, g (x,v) = c.tensorEv U v b := by
  obtain ⟨a,_,rfl⟩ := hg
  have ha : a x ∈ (LinearMap.ker (traceMap E k)) ⊔ U := by
    rw [hU.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨B,hB,D,hD,he⟩ := Submodule.mem_sup.mp ha
  have eq : traceMap E k (a x) = traceMap E k D := by
    rw [← he,map_add,LinearMap.mem_ker.mp hB,zero_add]
  exact ⟨⟨D,hD⟩,fun v => congrFun eq (c.θ v)⟩

variable {w₀ : E × Vel E → ℝ} {κ₀ : E × Vel E → G} {p q : G}
    {a : Atlas.Patch G H p} {K : Set E}

theorem outside_tensor_support (hk : IsClosed K) (hout : ∀ x ∉ K, ∀ v, w₀ (x,v) = 0) :
    exceptional w₀ k ⊆ K ×ˢ univ := by
  rintro ⟨x,v⟩ hirr
  refine ⟨?_,mem_univ _⟩
  by_contra hn
  apply hirr
  refine ⟨0,fun _ => ⟨0,fun _ => rfl⟩,?_⟩
  filter_upwards [continuousAt_fst.tendsto.eventually (hk.isOpen_compl.eventually_mem hn)]
    with z hz
  exact hout _ hz _

/-- The only remaining hypothesis on the regularity theorem concerns
a smooth representative on the negative side of a tangent hypersurface. -/
def TensorCrossing (T : FrameTransport c 0) (k : ℕ) (u : E × V → ℝ) (p : E × V) : Prop :=
  ∀ (A : Set V), IsOpen A → p.2 ∈ A →
  ∀ (b : E → E [×k]→L[ℝ] ℝ), ContDiff ℝ ∞ b →
  ∀ (s : E → ℝ), (∀ᶠ x in 𝓝 p.1, s x < 0 → ∀ v ∈ A, (u - c.tensorTrace b) (x,v) = 0) →
  (∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ s x) → s p.1 = 0 → fderiv ℝ s p.1 ≠ 0 →
  fderiv ℝ s p.1 (T.X p).1 = 0 → Regular (c.tensorFields k) u p

def GeodesicSegment.toTensorChart [FiniteDimensional ℝ E]
    (S : GeodesicSegment K c 0 κ₀ a q) (hU : IsCompl (LinearMap.ker (traceMap E k)) U)
    (hk : IsClosed K) (hout : ∀ x ∉ K, ∀ v, w₀ (x,v) = 0)
    (hs : ∀ v, ContDiff ℝ ∞ (fun x => w₀ (x,v)))
    (hd : Differentiable ℝ (w₀ ∘ c.lift))
    (hu : ∀ z, S.transport.op (w₀ ∘ c.lift) z = f z.1 (fun _ => (c.θ z.2).val))
    (dim : 2 ≤ Module.finrank ℝ E) (hσ : ContDiff ℝ ∞ S.transport.g.σ)
    (hΓ : ContDiff ℝ ∞ S.transport.g.Γ) (hi : ∀ x, (S.transport.g.σ x).IsInvertible)
    (hw : ∀ p : E × V, ∀ᶠ z : E × E in 𝓝 (p.1,(c.θ p.2).val),
      ContDiffAt ℝ ∞ (fun z : E × E => ‖z.2‖^k * (w₀ ∘ c.lift) (z.1,c.radial z.2)) z)
    (cross : ∀ t ∈ Ioo S.start S.stop, (∀ᶠ r in 𝓝 t, r ≠ t →
        Regular (c.tensorFields k) (w₀ ∘ c.lift) (S.path r)) →
      TensorCrossing S.transport k (w₀ ∘ c.lift) (S.path t)) :
    Lifts.Chart V U w₀ k κ₀ a q := by
  have inside := outside_tensor_support (k := k) hk hout
  have regular (z : E × V) (hz : z.1 ∉ K) : Regular (c.tensorFields k) (w₀ ∘ c.lift) z :=
    c.pull_tensor hs (Classical.byContradiction fun h => hz (@inside (c.lift z) h).1)
  refine {
    a := S.start
    b := S.stop
    w := w₀ ∘ c.lift
    P := c.tensorFields k
    ev := c.tensorEv U
    γ := S.path
    η := S.transport.X ∘ S.path
    ι := c.lift
    D := fun t => fderiv ℝ (a.coord ∘ κ₀ ∘ c.lift) (S.path t)
    cover := fun z hz => S.cover z (inside hz)
    equiv := fun _ _ => Eventually.of_forall fun _ => ⟨c.push_tensor,c.pull_tensor hs⟩
    enters := regular _ S.enters
    leaves := regular _ S.leaves
    motion := fun t ht => (S.charts t ht).tensor_motion hd hu
      (S.velocity t (Ioo_subset_Icc_self ht)).continuousAt
      ((isOpen_Ioo.eventually_mem ht).mono fun r hr =>
        congrArg a.coord ((S.chord r (Ioo_subset_Icc_self hr)).trans
          (S.chord t (Ioo_subset_Icc_self ht)).symm))
    lift := S.velocity
    chord := S.chord
    smooth := S.smooth
    cont := S.cont
    diff := fun t ht => (S.smooth t ht).self_of_nhds.hasStrictFDerivAt (by simp)
    sub := fun t ht => (S.charts t ht).toTimeChart.sub
    dim := S.dim
    variational := fun t ht u hu hne => (S.shooting t ht u hu hne).variation
    sep := c.tensor_separates hU
    pol := fun b => c.tensor_analytic b.val
    repr := c.tensor_repr hU
    angular := ?_
    cross := ?_ }
  · intro t ht his
    obtain ⟨r,hr,h⟩ := S.transport.tensor_angular_at_mark (p := S.path t) (f := f)
      (u := w₀ ∘ c.lift) dim (Eventually.of_forall fun _ => hσ.contDiffAt)
      (Eventually.of_forall fun _ => hΓ.contDiffAt) (hi _) (hw _)
      (Eventually.of_forall fun z => ⟨hd z,hu z⟩) (γ₀ := S.path) (a := t) rfl
      ((isOpen_Ioo.eventually_mem ht).mono fun r hr => S.velocity r (Ioo_subset_Icc_self hr)) his
    exact ⟨Metric.ball _ r,(convex_ball _ _).isPreconnected,Metric.isOpen_ball,
      Metric.mem_ball_self hr,fun v _ => Eventually.of_forall fun _ =>
        (hs (c.θ v)).contDiffAt,h⟩
  · intro t ht his A ho hv s hs' hs0 hsd htan b hb _ hz
    obtain ⟨B,hB,he⟩ := smooth_germ hb
    refine cross t ht his A ho hv (U.subtypeL ∘ B) (U.subtypeL.contDiff.comp hB)
      s ?_ hs' hs0 hsd htan
    filter_upwards [he,hz] with x hx hx'
    intro hneg v hA
    have h := hx' hneg v hA
    rw [hx] at h
    exact h

end
end OnePatch.Physical.Geometry.Contour
