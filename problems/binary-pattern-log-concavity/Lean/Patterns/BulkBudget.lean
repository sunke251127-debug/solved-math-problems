import Patterns.BulkReserve

/-! The exact change of variables and the first bound on the radius. -/

noncomputable section
namespace Patterns.Density.Barrier

theorem budget {p : ℕ} {x z : ℝ} (hp : 0 < p) (hx : 0 < x) (h : x < 1) (hz : 0 < z)
    (hd : profile p x z ≤ 1) :
    Budget (scale p x) (tilt (scale p x) (share p x z)) (1/p) := by
  exact (reserve hp hx h hz (le_refl 0) (by simpa using hd)).budget (le_refl 0)

variable {y a s : ℝ}

/-- The small root of y + 4/y = 12 cannot occur because y ≥ 1. -/
theorem Budget.coarse (hb : Budget y a s) (hy : 1 ≤ y) (ha : 0 < a) (hs : 0 < s) :
    11.656 < y := by
  have hy' : 0 < y := by linarith
  have hl : 4 ≤ 2/a + 2*a := by
    field_simp
    nlinarith [sq_nonneg (a - 1)]
  have ht : 12 < y + 4/y := by
    unfold Budget at hb
    linarith only [hb,hl,show 0 ≤ a^2/y + 2*a/y^2 + (4+2*y/a+2*a/y)*s by positivity]
  have h1 : 4/y ≤ 4 := (div_le_self (by norm_num) hy)
  have h2 : 8 < y := by linarith
  field_simp at ht
  by_contra! hx
  linarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ y-8 by linarith)]

end Patterns.Density.Barrier
