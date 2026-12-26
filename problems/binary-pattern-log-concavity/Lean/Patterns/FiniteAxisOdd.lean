import Patterns.FiniteAxisFlat
import Patterns.FiniteAxisFib

/-!
# Clear the odd branch and reflect the exact comparison

Both strict tests must hold at once. Their common truth is exactly
failure at a supported center. A successful sign check therefore
transports that failure to every larger positive weight.
-/

namespace Patterns.Weighted.FiniteAxis.IntPoly
open Axis Low Joint

def odd (P j : ℕ) (q : Ratio) : Coeff :=
  let t := fib P j
  add (mul (flat j q) (mul t t))
    (times (-((j:ℤ)+1)^2) (shift j q.den))

def single (P K : ℕ) (q : Ratio) : Bool :=
  check (flat K q) (odd P (firstOddAtLeast K) q)

variable {P K : ℕ} {x y z : ℝ} {c : Center}

theorem odd_value (hp : 1 ≤ P) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) (j : ℕ) :
    value z (odd P j (encode c)) =
      (oddGap j (z/(P:ℝ)^2) - c.gap z) * ((j:ℝ)+2) * (c.row z c.k)^2 *
        (value z (fib P j))^2 := by
  have ht := fib_pos hp hz j
  simp only [odd,value_add,value_mul,flat_value hz hi,value_times,value_shift,
    den_value hz,oddGap,loss_eq hp,scale]
  push_cast
  rw [show (j:ℝ)+1+1=j+2 by ring]
  field_simp
  ring

theorem odd_iff (hp : 1 ≤ P) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) (j : ℕ) :
    0 < value z (odd P j (encode c)) ↔ c.gap z < oddGap j (z/(P:ℝ)^2) := by
  rw [odd_value hp hz hi,mul_pos_iff_of_pos_right (sq_pos_of_pos (fib_pos hp hz j)),
    mul_pos_iff_of_pos_right (sq_pos_of_pos hi),
    mul_pos_iff_of_pos_right (by positivity : (0:ℝ)<j+2),sub_pos]

theorem compare_iff (hp : 1 ≤ P) (hz : 0 ≤ z) (hi : 0 < c.row z c.k) (K : ℕ) :
    c.gap z < reference P K z ↔
      0 < value z (flat K (encode c)) ∧
      0 < value z (odd P (firstOddAtLeast K) (encode c)) := by
  rw [flat_iff hz hi,odd_iff hp hz hi,reference,lt_min_iff]

theorem single_sound (hp : 1 ≤ P) (h : single P K (encode c)) (hx : 0 < x)
    (hy : x ≤ y) (hf : fails P K c x) : fails P K c y := by
  have hi := (c.row_transfer _ hx.le (hx.trans_le hy)).2 hf.2.1
  obtain ⟨ha,hb⟩ := (compare_iff hp hx.le hf.2.1 K).mp hf.2.2
  exact ⟨hf.1,hi,(compare_iff hp (hx.le.trans hy) hi K).mpr
    (check_sound h hx hy ha hb)⟩

end Patterns.Weighted.FiniteAxis.IntPoly
