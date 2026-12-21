import KReconstruct

/-! Regularity on the unit bundle, and analytic continuation across an angular
patch. The direction witnessing regularity can vary with the base point.
The tensor on both sides is obtained from fixed samples of the given solution. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6500

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace VelocityChart
variable (c : VelocityChart E V) {k : ℕ} {u : E × Vel E → ℝ} {z : E × V}

theorem push_tensor (h : Regular (c.tensorFields k) (u ∘ c.lift) z) :
    Regular (Fibre.fields E E k) u (c.lift z) := by
  obtain ⟨_,⟨a,_,rfl⟩,he⟩ := h
  refine ⟨fun y => diag (a y.1) y.2.val, fun x => ⟨a x, fun _ => rfl⟩, ?_⟩
  rw [← c.open_lift.map_nhds_eq,EventuallyEq,eventually_map]
  exact he

theorem pull_tensor [FiniteDimensional ℝ E]
    (hs : ∀ v : Vel E, ContDiff ℝ ∞ (fun x => u (x,v)))
    (h : Regular (Fibre.fields E E k) u (c.lift z)) :
    Regular (c.tensorFields k) (u ∘ c.lift) z := by
  obtain ⟨a,ha,he⟩ := h
  have ha' : ∀ x, ∃ b : E [×k]→L[ℝ] ℝ, ∀ v : Vel E, a (x,v) = diag b v.val := ha
  choose b hb using ha'
  refine c.regular_of_tensor_germ k ?_ b ?_
  · exact Eventually.of_forall fun v => Eventually.of_forall fun _ => (hs (c.θ v)).contDiffAt
  · filter_upwards [he.comp_tendsto (c.open_lift.continuous.tendsto z)] with q hq
    exact hq.trans (hb q.1 (c.θ q.2))

variable {w : E × V → ℝ} {A : Set V} {p : E} {s : E → ℝ}

/-- Analyticity of a single tensor trace on a velocity chart. -/
theorem tensor_analytic (a : E [×k]→L[ℝ] ℝ) :
    AnalyticOnNhd ℝ (fun v => diag a (c.θ v).val) A :=
  fun v _ => (Fibre.analytic a _ (mem_univ _)).comp (c.analytic v (mem_univ _))

/-- One regular velocity suffices on each analytic fibre. -/
theorem tensor_patch (ha : IsPreconnected A) {x : E}
    (ang : AnalyticOnNhd ℝ (fun v => w (x,v)) A)
    (hr : ∃ v ∈ A, Regular (c.tensorFields k) w (x,v)) :
    ∃ b : E [×k]→L[ℝ] ℝ, ∀ v ∈ A, w (x,v) = diag b (c.θ v).val := by
  obtain ⟨v,hv,_,⟨a,_,rfl⟩,he⟩ := hr
  have ht : Tendsto (fun u : V => (x,u)) (𝓝 v) (𝓝 (x,v)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have h : (fun u => w (x,u)) =ᶠ[𝓝 v] (fun u => diag (a x) (c.θ u).val) :=
    he.comp_tendsto ht
  exact ⟨a x,fun _ hu => ang.eqOn_of_preconnected_of_eventuallyEq
    (c.tensor_analytic (a x)) ha hv h hu⟩

/-- Fixed samples inside A determine the polynomial on every fibre.
The reconstruction lands in a complement of the kernel of diagonal evaluation. -/
theorem tensor_markers [FiniteDimensional ℝ E] (k : ℕ) (ho : IsOpen A) (hne : A.Nonempty) :
    ∃ I : Finset A, ∃ L : (I → ℝ) →L[ℝ] (E [×k]→L[ℝ] ℝ),
      ∀ b : E [×k]→L[ℝ] ℝ, ∀ v : V,
        diag (L (fun i => diag b (c.θ i.val.val).val)) (c.θ v).val = diag b (c.θ v).val := by
  classical
  obtain ⟨v,hv⟩ := hne
  letI := Projection.finite (E := E) k ℝ
  let S := Projection.traceMap E k
  obtain ⟨U,hU⟩ := (LinearMap.ker S).exists_isCompl
  let ev : V → U →ₗ[ℝ] ℝ := fun u =>
    (LinearMap.proj (c.θ u) : (Vel E → ℝ) →ₗ[ℝ] ℝ).comp (S.comp U.subtype)
  have sep (T : U) (hz : ∀ u ∈ A, ev u T = 0) : T = 0 := by
    have heq : ∀ᶠ z in 𝓝 (c.θ v), diag T.val z.val = diag (0 : E [×k]→L[ℝ] ℝ) z.val := by
      rw [← c.chart.map_nhds_eq,eventually_map]
      filter_upwards [ho.eventually_mem hv] with u hu
      exact hz u hu
    have hc := Fibre.determine T.val 0 _ heq
    have hker : T.val ∈ LinearMap.ker S :=
      LinearMap.mem_ker.mpr (funext fun z => congrFun hc z.val)
    exact Subtype.ext (show T.val = 0 from
      (hU.disjoint.le_bot (show T.val ∈ (LinearMap.ker S) ⊓ U from ⟨hker,T.property⟩)))
  obtain ⟨I,L,hL⟩ := finite_markers (E := ev) (A := A) sep
  refine ⟨I,U.subtypeL.comp L,?_⟩
  intro b u
  have ha : b ∈ (LinearMap.ker S) ⊔ U := by rw [hU.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨B,hB,D,hD,rfl⟩ := Submodule.mem_sup.mp ha
  have he : S (B+D) = S D := by rw [map_add,LinearMap.mem_ker.mp hB,zero_add]
  change S ((L (fun i => S (B+D) (c.θ i.val.val))).val) (c.θ u) = S (B+D) (c.θ u)
  rw [he]
  exact congrArg (fun t : U => S t.val (c.θ u)) (hL ⟨D,hD⟩)


/-- A single smooth tensor works for the whole connected angular patch
on the negative side. Its coefficients are obtained from the solution
near p, without any given extension of the one-sided coefficients. -/
theorem tensor_fixed_patch [FiniteDimensional ℝ E]
    (ha : IsPreconnected A) (ho : IsOpen A) (hne : A.Nonempty)
    (smooth : ∀ v ∈ A, ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ (fun x => w (x,v)) y)
    (ang : ∀ᶠ x in 𝓝 p, AnalyticOnNhd ℝ (fun v => w (x,v)) A)
    (side : ∀ᶠ x in 𝓝 p, s x < 0 → ∃ v ∈ A, Regular (c.tensorFields k) w (x,v)) :
    ∃ a : E → E [×k]→L[ℝ] ℝ, ContDiff ℝ ∞ a ∧
      (∀ᶠ x in 𝓝 p, s x < 0 → ∀ v ∈ A, w (x,v) - diag (a x) (c.θ v).val = 0) ∧
      (∀ᶠ x in 𝓝 p, AnalyticOnNhd ℝ (fun v => w (x,v) - diag (a x) (c.θ v).val) A) := by
  obtain ⟨I,L,hL⟩ := c.tensor_markers k ho hne
  let samples := fun x (i : I) => w (x,i.val.val)
  have hd : ∀ᶠ x in 𝓝 p, ∀ i : I, ContDiffAt ℝ ∞ (fun y => samples y i) x :=
    eventually_all.mpr fun i => smooth _ i.val.property
  have hs : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ (L ∘ samples) x := by
    filter_upwards [hd] with x hx
    exact L.contDiff.contDiffAt.comp x (contDiffAt_pi.mpr hx)
  obtain ⟨a,ha',he⟩ := smooth_germ hs
  refine ⟨a,ha',?_,?_⟩
  · filter_upwards [ang,side,he] with x hx hr hex
    intro hneg v hv
    obtain ⟨b,hb⟩ := c.tensor_patch ha hx (hr hneg)
    have hd' : samples x = fun i : I => diag b (c.θ i.val.val).val :=
      funext fun i => hb _ i.val.property
    rw [← hex,comp_apply,hd',hL,hb v hv,sub_self]
  · exact ang.mono fun x hx => hx.sub (c.tensor_analytic (a x))

end VelocityChart
end
end OnePatch.Physical.Geometry.Contour
