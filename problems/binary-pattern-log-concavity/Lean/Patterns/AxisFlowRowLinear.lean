import Patterns.AxisFlowRowRates
import Patterns.AxisFlowRowScaled

/-!
# A linear cost for general diagonal products

For an unmarked length i and s−i free factors the total cost is
s−i+bi. It is at most bk+1 for every b ≥ 1 in the two adjacent
degrees. The same comparison works for either boundary.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

theorem AtRate.tiles (h : AtRate b p m.z) (c i : ℕ) :
    Condition (c+b*i) (Dimer.tiles (Weighted.bare m) p c i) := by
  induction c with
  | zero =>
    rw [tiled_bare,zero_add]
    exact (h i).2
  | succ c ih =>
    rw [← Dimer.extra,show c+1+b*i=1+(c+b*i) by omega]
    exact prepend unit_kernel free_condition (Fibre.bare_smooth h.smooth _ _) ih

theorem AtRate.budget (h : AtRate b p m.z) (hb : 1 ≤ b) :
    TrackBudget m p k s (b*k+1) := by
  refine ⟨h.smooth,?_⟩
  intro i hi hik hs hsk
  have ht := h.tiles (s-i) i
  have hu : s-i+b*i ≤ b*k+1 := by
    have hx := Nat.mul_le_mul_right (k-i) hb
    rw [one_mul,Nat.mul_sub] at hx
    have hy := Nat.mul_le_mul_left b hik
    omega
  have hv := ht.increase (Fibre.bare_smooth h.smooth _ _) hu
  rw [expansion,Nat.sub_add_cancel hi,show s=s-1+1 by omega,tiled_track] at hv
  exact hv

theorem AtRate.diagonal (h : AtRate b p m.z) (hp : 1 ≤ p) (hd : 1 ≤ b)
    (hsk : s ≤ k+1) (hrk : r ≤ k+1) (hs : 1 ≤ s) (hr : 2 ≤ r)
    (hl : r ≤ s+1) (hn : r-1+s ≤ n) (hb : 0 < entryAt m p n r s) :
    (((b:ℝ)*k+1)+1)*(entryAt m p n (r-1) (s-1)*entryAt m p n (r+1) (s+1)) ≤
      ((b:ℝ)*k+1)*(entryAt m p n (r-1) s*entryAt m p n (r+1) s) := by
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using
    (h.budget (k:=k) (s:=s) hd).diagonal hp hsk hrk hs hr hl hn hb

end RowNewton

end Patterns.Weighted.AxisFlow
