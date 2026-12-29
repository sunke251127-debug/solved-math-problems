import Patterns.AxisFlowRowParameters

/-!
# The scaled comparison for unmarked rows

A single shortest tile proves positivity in the interior.
At a positive lower prefix the order in slot count moves
the upper factor without any division by a zero entry.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

theorem positive (m : Model Z) (hp : 1 ≤ p) (hn : a+i+s ≤ n) :
    0 < row m p s n i a := by
  induction i generalizing a with
  | zero =>
    rw [row,shifted,if_pos (by omega)]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  | succ i ih =>
    have h := ih (a:=a+1) (by omega)
    have ht : 0 < Fibre.spread m p s n i a := by
      refine h.trans_le ?_
      simpa using single_le_sum (f:=fun q => row m p s n i (a+q+1))
        (fun _ _ => Fibre.row_nn _ _ _ _ _ _) (show 0 ∈ range p from mem_range.mpr hp)
    cases i with
    | zero =>
      rw [Fibre.start]
      exact add_pos_of_pos_of_nonneg ht (mul_nonneg m.hb (Fibre.row_nn _ _ _ _ _ _))
    | succ j =>
      rw [Fibre.advance]
      exact add_pos_of_pos_of_nonneg ht (mul_nonneg m.hz (Fibre.row_nn _ _ _ _ _ _))

theorem TrackBudget.compare (h : TrackBudget m p k s t) (hp : 1 ≤ p)
    (hs : 1 ≤ s) (hsk : s ≤ k+1) (hik : i ≤ k) (hi : i ≤ s)
    (hij : i ≤ j) (hj : j ≤ i+2) (hn : i+s ≤ n) :
    ((t:ℝ)+1)*plain m p i n (s-1)*plain m p j n (s+1) ≤
      (t:ℝ)*plain m p i n s*plain m p j n s := by
  have hf := Fibre.bare_kernel h.smooth (show i ≤ s-1+1 by omega)
  have ho := ordered (m:=m) h.smooth hi hij hj
  have hx : 0 < Avoid.track (Weighted.bare m) p i s (n+1) :=
    positive _ hp (by omega : 0+i+s ≤ n)
  have ht := h.track hi hik hs hsk
  have hr : unitPart ⊛ Avoid.track (Weighted.bare m) p i (s-1)=
      Avoid.track (Weighted.bare m) p i s := by rw [Fibre.raise,Nat.sub_add_cancel hs]
  rw [← hr] at ho hx
  have hu := bridge hf ht ho hx (Fibre.track_nn _ _ _ _ _)
  rw [hr,Fibre.raise] at hu
  exact hu

theorem Certified.compare (h : Certified p m.z) (hp : 1 ≤ p) (hk : 2 ≤ k)
    (hs : 1 ≤ s) (hsk : s ≤ k+1) (hik : i ≤ k) (hi : i ≤ s)
    (hij : i ≤ j) (hj : j ≤ i+2) (hn : i+s ≤ n) :
    (2*(k:ℝ)+1)*plain m p i n (s-1)*plain m p j n (s+1) ≤
      2*(k:ℝ)*plain m p i n s*plain m p j n s := by
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using (h.budget (s:=s) hk).compare hp hs hsk hik hi hij hj hn

end RowNewton

end Patterns.Weighted.AxisFlow
