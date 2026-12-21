import RChartScalar

/-! The physical form and phase chart on an actual rescaled box. -/
namespace OnePatch.Physical.Geometry.Contour.BoxFrame
open Recenter Boxes Concrete Set Metric MeasureTheory
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 190000

variable {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Fintype ι] {a c : ℝ} {E : ι → V} {e : V →ₗ[ℝ] (ι → ℝ)}
    {Γ : SprayPoly.Gamma (Phase V) ι}

def form (E : ι → V) (e : V →ₗ[ℝ] (ι → ℝ)) (Γ : SprayPoly.Gamma (Phase V) ι)
    (u : ι → ℝ) (d h m : ℝ) : Form (Phase V) ι where
  S := start V
  T := Boxes.radial V
  Y := baseAxis 1 0
  Z k := baseAxis 0 (E k)
  U k := Boxes.slope (E k)
  b := SprayPoly.B (fun k => scalar (U e k)) (fun k => scalar (B e k))
  q := SprayPoly.q Γ (SprayPoly.slope (fun k => scalar (U e k))
    (fun k => scalar (B e k)) u d) d
  g := SprayPoly.g Γ (SprayPoly.slope (fun k => scalar (U e k))
    (fun k => scalar (B e k)) u d)
  c := SprayPoly.c Γ (SprayPoly.slope (fun k => scalar (U e k))
    (fun k => scalar (B e k)) u d) d h m
  r := scalar R
  radial := one rfl

variable [DecidableEq ι] {u : ι → ℝ} {d h m : ℝ}

omit [FiniteDimensional ℝ V] in
theorem Ortho.dual_deriv (o : Ortho E e) (k j : ι) {L : Phase V →L[ℝ] ℝ}
    {v : Phase V} (h : L v = e (E k) j) :
    dc v (scalar L) = if k = j then 1 else 0 := by
  rw [deriv,h,o.dual]
  split <;> simp

theorem Ortho.bounded (o : Ortho E e) :
    ∀ v ∈ full (form E e Γ u d h m) (imag E), ‖v‖ ≤ 1 :=
  NormalTail.full_bound rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) o.unit

variable [MeasurableSpace V] {μ : Measure (Phase V)} {Λ : Set (Phase V)}

def coordinates (o : Ortho E e) (μ : Measure (Phase V)) (Λ : Set (Phase V)) :
    Curvature.Coordinates ι (mult μ Λ) where
  U k := coord μ Λ (Boxes.slope (E k))
  V k := coord μ Λ (imag E k)
  u k := scalar (U e k)
  β k := scalar (B e k)
  uu _ _ := compatible _ _ _ _
  uv _ _ := compatible _ _ _ _
  vv _ _ := compatible _ _ _ _
  du k j := o.dual_deriv k j (L := U e j) (v := Boxes.slope (E k)) rfl
  db k j := o.dual_deriv k j (L := B e j) (v := imag E k) rfl
  ub k j := zero (L := B e j) (v := Boxes.slope (E k)) (map_zero (card e j))
  vu k j := zero (L := U e j) (v := imag E k) (map_zero (card e j))

def chart (o : Ortho E e) (μ : Measure (Phase V)) (Λ : Set (Phase V))
    (Γ : SprayPoly.Gamma (Phase V) ι) (u : ι → ℝ) (d h m : ℝ) :
    Chart μ Λ (form E e Γ u d h m) (imag E) where
  a := coordinates o μ Λ
  U _ := rfl
  V _ := rfl
  slope _ := rfl
  fu j := by
    refine ⟨?_,?_,?_,fun _ => ?_⟩
    all_goals apply zero; exact map_zero (card e j)
  fb j := by
    refine ⟨?_,?_,?_,fun _ => ?_⟩
    all_goals apply zero; exact map_zero (card e j)

theorem box (o : Ortho E e) :
    BoxCoordinates (chart o μ Λ Γ u d h m) (scalar S) (scalar Y) (fun k => scalar (Z e k))
      (e : V → ι → ℝ) :=
  ⟨o.norm,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

theorem phase (o : Ortho E e) (hΛ : IsOpen Λ) :
    PhaseSetup (chart o μ Λ Γ u d h m) (scalar S) (scalar Y) (fun k => scalar (Z e k)) := by
  refine ⟨hΛ,zero rfl,one rfl,zero rfl,⟨?_,fun _ => ?_⟩,⟨?_,fun _ => ?_⟩,
    fun _ => ⟨?_,?_⟩,fun _ => ⟨?_,?_⟩,fun _ => ⟨?_,?_⟩,fun j _ => ⟨?_,?_⟩⟩
  all_goals apply zero
  all_goals first | rfl | exact map_zero (card e _)

end
end OnePatch.Physical.Geometry.Contour.BoxFrame
