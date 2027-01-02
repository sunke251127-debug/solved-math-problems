import Patterns.AxisFraction

/-!
# The long-word endpoint

For an odd score j, profile evaluated at p²/(p²+4z) is the first
correction in direction IV (see AxisRatio). Its dependence on the
weight z is strictly decreasing. All sign tests are in the original
weight, including the statement about existence of a unique root.
-/

noncomputable section
namespace Patterns.Weighted.Axis
open Set

/-- The inverse discriminant, in the original activity coordinate. -/
def coord (P : ℕ) (z : ℝ) : ℝ := (P : ℝ)^2 / ((P : ℝ)^2 + 4*z)

/-- Group the second difference as two losses from the same upper branch. -/
def profile (P j : ℕ) (y : ℝ) : ℝ :=
  P + 1 + upper j y -
    (((j:ℝ)+2)^2 * (upper j y - lower (j+1) y) +
      (j:ℝ)^2 * (upper j y - lower (j-1) y)) / 2

def firstCoeff (P j : ℕ) (z : ℝ) : ℝ := profile P j (coord P z)

variable {P j : ℕ} {z w : ℝ}

theorem profile_continuous (P j : ℕ) : ContinuousOn (profile P j) (Icc 0 1) :=
  (continuousOn_const.add (upper_continuous j)).sub
    (((continuousOn_const.mul ((upper_continuous j).sub (lower_continuous (j+1)))).add
      (continuousOn_const.mul ((upper_continuous j).sub (lower_continuous (j-1))))).div_const 2)

theorem profile_strict (P : ℕ) (hj : 1 ≤ j) :
    StrictMonoOn (profile P j) (Icc 0 1) := by
  obtain ⟨i,rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
  intro u hu v hv h
  have a := mul_le_mul_of_nonneg_left (right_anti (i+1) hu hv h.le)
    (sq_nonneg (((i+1:ℕ):ℝ)+2))
  have b := mul_le_mul_of_nonneg_left (left_anti i hu hv h.le)
    (sq_nonneg ((i+1:ℕ):ℝ))
  simp only [profile, Nat.add_one_sub_one]
  linarith only [a,b,upper_strict i hu hv h]

theorem profile_zero (P j : ℕ) : profile P j 0 = (P:ℝ) - j := by
  simp only [profile, lower_zero, upper_zero]
  field_simp
  ring

theorem profile_one (P j : ℕ) : profile P j 1 = (P:ℝ) + 2 := by
  simp only [profile, lower_one, upper_one]
  ring

theorem coord_pos (hp : 1 ≤ P) (hz : 0 ≤ z) : 0 < coord P z := by
  have : 0 < (P:ℝ) := by exact_mod_cast hp
  unfold coord
  positivity

theorem coord_mem (hp : 1 ≤ P) (hz : 0 ≤ z) : coord P z ∈ Icc (0:ℝ) 1 := by
  have : 0 < (P:ℝ) := by exact_mod_cast hp
  exact ⟨(coord_pos hp hz).le, (div_le_one (by positivity)).mpr
    (le_add_of_nonneg_right (by positivity))⟩

theorem coord_zero (hp : 1 ≤ P) : coord P 0 = 1 := by
  have : 0 < (P:ℝ) := by exact_mod_cast hp
  simp [coord, div_self (show (P:ℝ)^2 ≠ 0 by positivity)]

theorem coord_anti (hp : 1 ≤ P) : StrictAntiOn (coord P) (Ici 0) := by
  intro z hz w _ h
  have : 0 < (P:ℝ) := by exact_mod_cast hp
  have : 0 ≤ z := hz
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)

theorem coeff_strict (hp : 1 ≤ P) (hj : 1 ≤ j) :
    StrictAntiOn (firstCoeff P j) (Ici 0) := by
  intro z hz w hw h
  exact profile_strict P hj (coord_mem hp hw) (coord_mem hp hz) (coord_anti hp hz hw h)

theorem coeff_zero (hp : 1 ≤ P) (j : ℕ) : firstCoeff P j 0 = (P:ℝ)+2 := by
  rw [firstCoeff, coord_zero hp, profile_one]

theorem coeff_lower (hp : 1 ≤ P) (hj : 1 ≤ j) (hz : 0 ≤ z) :
    (P:ℝ) - j < firstCoeff P j z := by
  rw [← profile_zero]
  exact profile_strict P hj (left_mem_Icc.mpr zero_le_one) (coord_mem hp hz) (coord_pos hp hz)

theorem coeff_pos_of_le (hp : 1 ≤ P) (hj : 1 ≤ j) (h : j ≤ P) (hz : 0 ≤ z) :
    0 < firstCoeff P j z :=
  lt_of_le_of_lt (sub_nonneg.mpr (by exact_mod_cast h)) (coeff_lower hp hj hz)

/-- The parameter at y=0 corresponds to infinite activity. This endpoint
is excluded, even when the limiting coefficient vanishes. -/
theorem root_iff (hp : 1 ≤ P) (hj : 1 ≤ j) :
    (∃! W : ℝ, 0 < W ∧ firstCoeff P j W = 0) ↔ P < j := by
  constructor
  · rintro ⟨W,⟨hw,he⟩,_⟩
    exact lt_of_not_ge fun h => (coeff_pos_of_le hp hj h hw.le).ne' he
  intro h
  have hp' : 0 < (P:ℝ) := by exact_mod_cast hp
  have h₀ : profile P j 0 < 0 := by
    rw [profile_zero]
    exact sub_neg.mpr (by exact_mod_cast h)
  have h₁ : 0 < profile P j 1 := by rw [profile_one]; positivity
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc zero_le_one (profile_continuous P j)
    (show (0:ℝ) ∈ Icc _ _ from ⟨h₀.le,h₁.le⟩)
  have hy₀ : 0 < y := hy.1.lt_of_ne fun e => h₀.ne (e.symm ▸ he)
  have hy₁ : y < 1 := hy.2.lt_of_ne fun e => h₁.ne' (e ▸ he)
  let W := (P:ℝ)^2 * (1-y)/(4*y)
  have hw : 0 < W := div_pos (mul_pos (by positivity) (by linarith)) (by positivity)
  have hyw : coord P W = y := by
    rw [coord, div_eq_iff (by positivity)]
    unfold W
    field_simp
    ring
  have hc : firstCoeff P j W = 0 := by rw [firstCoeff, hyw, he]
  refine ⟨W, ⟨hw,hc⟩, ?_⟩
  rintro v ⟨hv,hv'⟩
  exact (coeff_strict hp hj).injOn hv.le hw.le (hv'.trans hc.symm)

theorem coeff_sign (hp : 1 ≤ P) (hj : 1 ≤ j) (hw : 0 < w)
    (he : firstCoeff P j w = 0) (hz : 0 ≤ z) :
    (0 < firstCoeff P j z ↔ z < w) ∧ (firstCoeff P j z < 0 ↔ w < z) := by
  have h : StrictAntiOn (firstCoeff P j) (Ici 0) := coeff_strict hp hj
  rw [← he]
  exact ⟨⟨fun e => lt_of_not_ge fun l => e.not_ge (h.antitoneOn hw.le hz l), h hz hw.le⟩,
         ⟨fun e => lt_of_not_ge fun l => e.not_ge (h.antitoneOn hz hw.le l), h hw.le hz⟩⟩

end Patterns.Weighted.Axis
