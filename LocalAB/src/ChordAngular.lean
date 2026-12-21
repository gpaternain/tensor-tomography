import ChordPrep
import SmoothGerm

/-! Angular coordinates identify smooth one-form germs with regular
points. In the sphere definition, the coefficients of the representing
field can be completely arbitrary. Local smoothness is recovered by
finite sampling before using a cutoff. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology OnePatch.Boundary OnePatch.Geometry OnePatch.RankTwo
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 120000


variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

structure VelocityChart (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  θ : V → Vel E
  chart : Topology.IsOpenEmbedding θ
  analytic : AnalyticOnNhd ℝ (fun v => (θ v).val) univ

namespace VelocityChart
variable (c : VelocityChart E V)

def lift (z : E × V) : E × Vel E := (z.1,c.θ z.2)
def ev (v : V) : Form E →ₗ[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ (c.θ v).val).toLinearMap

def trace (a : E → Form E) (z : E × V) := a z.1 (c.θ z.2).val

def fields : Set (E × V → ℝ) := {f | ∃ a : E → Form E, ContDiff ℝ ∞ a ∧ f = c.trace a}

theorem member (a : E → Form E) (ha : ContDiff ℝ ∞ a) :
    (fun z => c.ev z.2 (a z.1)) ∈ c.fields := ⟨a,ha,rfl⟩

theorem repr (f : E × V → ℝ) (hf : f ∈ c.fields) (x : E) :
    ∃ b, ∀ v, f (x,v) = c.ev v b := by
  obtain ⟨a,_,rfl⟩ := hf
  exact ⟨a x,fun _ => rfl⟩

theorem polynomial (b : Form E) : AnalyticOnNhd ℝ (fun v => c.ev v b) univ :=
  fun v hv => (b.analyticAt _).comp (c.analytic v hv)

theorem separates (b : Form E) (h : ∀ v, c.ev v b = 0) : b = 0 := by
  let a := (continuousMultilinearCurryFin1 ℝ E ℝ).symm b
  have e (x : E) : diag a x = b x := by
    rw [← RankTwo.one]
    exact DFunLike.congr_fun ((continuousMultilinearCurryFin1 ℝ E ℝ).apply_symm_apply b) _
  have he : ∀ᶠ w in 𝓝 (c.θ 0), diag a w.val = diag (0 : E [×1]→L[ℝ] ℝ) w.val := by
    rw [← c.chart.map_nhds_eq,eventually_map]
    exact Eventually.of_forall fun v => (e _).trans (h v)
  have hz := Fibre.determine a 0 _ he
  ext x
  exact (e x).symm.trans (congrFun hz x)

theorem open_lift : Topology.IsOpenEmbedding c.lift :=
  Topology.IsOpenEmbedding.id.prodMap c.chart

theorem push {u : E × Vel E → ℝ} {z : E × V}
    (h : Regular c.fields (u ∘ c.lift) z) : Regular (Fibre.fields E E 1) u (c.lift z) := by
  obtain ⟨f,⟨a,_,rfl⟩,he⟩ := h
  refine ⟨fun y => a y.1 y.2.val,?_,?_⟩
  · intro x
    refine ⟨(continuousMultilinearCurryFin1 ℝ E ℝ).symm (a x),fun v => ?_⟩
    rw [← RankTwo.one,LinearIsometryEquiv.apply_symm_apply]
  · rw [← c.open_lift.map_nhds_eq,EventuallyEq,eventually_map]
    exact he

theorem pull [FiniteDimensional ℝ E] {u : E × Vel E → ℝ} {z : E × V}
    (hs : ∀ v : Vel E, ContDiff ℝ ∞ (fun x => u (x,v)))
    (h : Regular (Fibre.fields E E 1) u (c.lift z)) :
    Regular c.fields (u ∘ c.lift) z := by
  obtain ⟨f,hf,he⟩ := h
  have he' : u ∘ c.lift =ᶠ[𝓝 z] f ∘ c.lift :=
    he.comp_tendsto (c.open_lift.continuous.tendsto z)
  obtain ⟨x,v⟩ := z
  rw [EventuallyEq,nhds_prod_eq,eventually_prod_iff] at he'
  obtain ⟨s,hs',t,ht,he'⟩ := he'
  have sep (a : Form E) (ha : ∀ w ∈ {w | t w}, c.ev w a = 0) : a = 0 := by
    have ha' : (fun w => c.ev w a) =ᶠ[𝓝 v] fun _ => (0:ℝ) := ht.mono ha
    exact c.separates a (congrFun ((c.polynomial a).eq_of_eventuallyEq analyticOnNhd_const ha'))
  obtain ⟨I,L,hL⟩ := finite_markers (E := c.ev) (A := {w | t w}) sep
  let data (y : E) (i : I) := u (y,c.θ i.val.val)
  have hd : ContDiff ℝ ∞ data := contDiff_pi.mpr (fun i => hs _)
  refine ⟨_,c.member (L ∘ data) (L.contDiff.comp hd),?_⟩
  rw [EventuallyEq,nhds_prod_eq,eventually_prod_iff]
  refine ⟨s,hs',t,ht,?_⟩
  intro y hy w hw
  obtain ⟨b,hb⟩ := hf y
  let a := continuousMultilinearCurryFin1 ℝ E ℝ b
  have eq (r) (hr : t r) : u (y,c.θ r) = c.ev r a :=
    (he' hy hr).trans ((hb _).trans (RankTwo.one b _).symm)
  have heq : data y = fun i : I => c.ev i.val.val a := funext fun i => eq _ i.val.property
  change u (y,c.θ w) = c.ev w (L (data y))
  rw [heq,hL,eq w hw]

end VelocityChart
end
end OnePatch.Physical.Geometry.Contour
