import BoxMass

/-!
Real translation directions for the fixed-imaginary-slope estimate.
The two distinguished coordinate blocks in the maximum norm may
change simultaneously without doubling the support enlargement.
-/
namespace OnePatch.Boxes
open Set
noncomputable section

variable {V : Type*} [NormedAddCommGroup V]

def Good (v : Phase V) : Prop := v.2 = 0 ∧ ‖v.1‖ ≤ 1

def radial (V : Type*) [NormedAddCommGroup V] : Phase V := (shift 1 0,0)
def slope (u : V) : Phase V := (shift 0 u,0)

theorem good_pair {a : ℝ} {u : V} (ha : |a| ≤ 1) (hu : ‖u‖ ≤ 1) :
    Good (V := V) (shift a u,0) := by
  refine ⟨rfl, ?_⟩
  rw [norm_shift]
  exact max_le hu ha

theorem good_radial : Good (radial V) :=
  good_pair (by simp) (by simp)

theorem good_slope {u : V} (hu : ‖u‖ ≤ 1) : Good (slope u) :=
  good_pair (by simp) hu

theorem good_plus {u : V} (hu : ‖u‖ ≤ 1) : Good (radial V + slope u) := by
  have he : radial V + slope u = (shift 1 u,0) := by
    simp [radial,slope,shift,Prod.mk_add_mk]
  rw [he]
  exact good_pair (by simp) hu

theorem good_minus {u : V} (hu : ‖u‖ ≤ 1) : Good (radial V - slope u) := by
  have he : radial V - slope u = (shift 1 (-u),0) := by
    simp [radial,slope,shift,Prod.mk_sub_mk]
  rw [he]
  exact good_pair (by simp) (by rwa [norm_neg])

variable [NormedSpace ℝ V] {c b : ℝ} {v : Phase V}

theorem good_displacement (hv : Good v) (y : ℝ) :
    y • v = (y • v.1,0) ∧ ‖y • v.1‖ ≤ |y| := by
  refine ⟨Prod.ext rfl ?_, ?_⟩
  · change y • v.2 = 0
    rw [hv.1,smul_zero]
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hv.2

theorem good_shift (hc : 0 < c) (hb : 0 < b) (hv : Good v) :
    ∀ y : ℝ, |y| ≤ c/8 → MapsTo (· + y • v) (collar V c b) (outer V c b) := by
  intro y hy
  obtain ⟨he,hb'⟩ := good_displacement hv y
  rw [he]
  exact shift_collar hc hb _ (hb'.trans hy)

theorem good_full (hc : 0 < c) (hb : 0 < b) (hv : Good v) :
    ∀ y : ℝ, |y| ≤ c/8 →
      MapsTo (· + y • v) (closedOmega V c b (33/16)) (omega V c b 3) := by
  intro y hy
  obtain ⟨he,hb'⟩ := good_displacement hv y
  rw [he]
  exact shift_full hc hb _ (hb'.trans hy)

end
end OnePatch.Boxes
