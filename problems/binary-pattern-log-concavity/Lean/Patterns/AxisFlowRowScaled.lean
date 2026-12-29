import Patterns.AxisFlowRowComparison

/-!
# A common factor for the two boundary choices

After reinserting the boundary, both factors have a
common parameter 2k. This loose version allows longer
basic blocks when factoring the unmarked rows.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

def entryAt (m : Model Z) (p n r s : ℕ) := row m p s n r 0

theorem expand_row (m : Model Z) (p n s : ℕ) (hr : 1 ≤ r) :
    entryAt m p n r s=plain m p r n s+m.boundary*plain m p (r-1) n s := by
  rw [entryAt,row_decomp,if_neg (by omega)]

theorem TrackBudget.left (h : TrackBudget m p k s t) (hp : 1 ≤ p)
    (hsk : s ≤ k+1) (hrk : r ≤ k+1) (hs : 1 ≤ s) (hr : 2 ≤ r)
    (hl : r ≤ s+1) (hn : r-1+s ≤ n) :
    ((t:ℝ)+1)*entryAt m p n (r-1) (s-1)*entryAt m p n r (s+1) ≤
      (t:ℝ)*entryAt m p n (r-1) s*entryAt m p n r s := by
  have ha := h.compare hp hs hsk (by omega) (show r-1 ≤ s by omega)
    (show r-1 ≤ r by omega) (by omega) hn
  have hb := h.compare hp hs hsk (by omega) (show r-1 ≤ s by omega) le_rfl (by omega) hn
  have hc := h.compare hp hs hsk (by omega) (show r-1-1 ≤ s by omega)
    (show r-1-1 ≤ r by omega) (by omega) (show r-1-1+s ≤ n by omega)
  have hd := h.compare hp hs hsk (by omega) (show r-1-1 ≤ s by omega)
    (show r-1-1 ≤ r-1 by omega) (by omega) (show r-1-1+s ≤ n by omega)
  rw [expand_row m p _ _ (show 1 ≤ r-1 by omega),expand_row m p _ _ (show 1 ≤ r by omega),
    expand_row m p _ _ (show 1 ≤ r-1 by omega),expand_row m p _ _ (show 1 ≤ r by omega)]
  linarith only [ha,mul_le_mul_of_nonneg_left hb m.hb,mul_le_mul_of_nonneg_left hc m.hb,
    mul_le_mul_of_nonneg_left hd (sq_nonneg m.boundary)]

theorem Certified.left (h : Certified p m.z) (hp : 1 ≤ p) (hk : 2 ≤ k)
    (hsk : s ≤ k+1) (hrk : r ≤ k+1) (hs : 1 ≤ s) (hr : 2 ≤ r)
    (hl : r ≤ s+1) (hn : r-1+s ≤ n) :
    (2*(k:ℝ)+1)*entryAt m p n (r-1) (s-1)*entryAt m p n r (s+1) ≤
      2*(k:ℝ)*entryAt m p n (r-1) s*entryAt m p n r s := by
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using (h.budget (s:=s) hk).left hp hsk hrk hs hr hl hn

theorem TrackBudget.diagonal (h : TrackBudget m p k s t) (hp : 1 ≤ p)
    (hsk : s ≤ k+1) (hrk : r ≤ k+1) (hs : 1 ≤ s) (hr : 2 ≤ r)
    (hl : r ≤ s+1) (hn : r-1+s ≤ n) (hb : 0 < entryAt m p n r s) :
    ((t:ℝ)+1)*(entryAt m p n (r-1) (s-1)*entryAt m p n (r+1) (s+1)) ≤
      (t:ℝ)*(entryAt m p n (r-1) s*entryAt m p n (r+1) s) := by
  have hx := h.left hp hsk hrk hs hr hl hn
  have hy := Fibre.forward h.smooth hl n
  apply le_of_mul_le_mul_right _ hb
  unfold entryAt at *
  linarith only [mul_le_mul_of_nonneg_right hx (Fibre.row_nn m p s n (r+1) 0),
    mul_le_mul_of_nonneg_left hy
      (mul_nonneg (by positivity : 0 ≤ (t:ℝ)+1) (Fibre.row_nn m p (s-1) n (r-1) 0))]

theorem Certified.diagonal (h : Certified p m.z) (hp : 1 ≤ p) (hk : 2 ≤ k)
    (hsk : s ≤ k+1) (hrk : r ≤ k+1) (hs : 1 ≤ s) (hr : 2 ≤ r)
    (hl : r ≤ s+1) (hn : r-1+s ≤ n) (hb : 0 < entryAt m p n r s) :
    (2*(k:ℝ)+1)*(entryAt m p n (r-1) (s-1)*entryAt m p n (r+1) (s+1)) ≤
      2*(k:ℝ)*(entryAt m p n (r-1) s*entryAt m p n (r+1) s) := by
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using (h.budget (s:=s) hk).diagonal hp hsk hrk hs hr hl hn hb

end RowNewton

end Patterns.Weighted.AxisFlow
