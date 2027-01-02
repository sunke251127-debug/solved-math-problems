import Patterns.WeightedRows

/-!
# The single sign change in a paired difference

For a fixed total, larger distances can only favor the first
term. The comparison is written without dividing by either
of the profile factors, which can vanish at an endpoint.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

variable {A B d e x y u v : ℝ}

def bracket (A B d x y : ℝ) := (A*d-B)*x - (A*d+B)*y

theorem bracket_order (ha : 0 < A) (hb : 0 < B) (hd : 0 ≤ d)
    (he : d ≤ e) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x ≤ u) (hv : v ≤ y)
    (h : 0 < bracket A B d x y) : 0 ≤ bracket A B e u v := by
  have hz : 0 < A*d+B := by positivity
  have hf : 0 < A*d-B := by
    by_contra hh
    exact h.not_ge (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hh) hx).trans
      (mul_nonneg hz.le hy)))
  have hxy : y ≤ x := by
    by_contra hh
    have hw := mul_le_mul (show A*d-B ≤ A*d+B by linarith)
      (le_of_not_ge hh) hx hz.le
    exact h.not_ge (sub_nonpos.mpr hw)
  have ht : A*d ≤ A*e := mul_le_mul_of_nonneg_left he ha.le
  have ht' : 0 ≤ A*e-B := by linarith
  have hs : 0 ≤ A*e+B := by linarith
  calc
    _ ≤ bracket A B d x y := h.le
    _ ≤ bracket A B e x y := by
      unfold bracket
      linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hxy)]
    _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_left hu ht') (mul_le_mul_of_nonneg_left hv hs)

theorem outward (ha : 0 < A) (hb : 0 < B) (hd : 0 ≤ d)
    (he : d ≤ e) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x ≤ u) (hv : v ≤ y)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : 0 < p * bracket A B d x y) : 0 ≤ q * bracket A B e u v := by
  apply mul_nonneg hq
  exact bracket_order ha hb hd he hx hy hu hv
    (pos_of_mul_pos_right h hp)

end Patterns.Weighted.DimerSign
