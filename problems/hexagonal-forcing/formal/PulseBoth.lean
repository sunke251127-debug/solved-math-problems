import PulseSparse

/-! Integer reconstruction in either orientation for the full range
of residual charges. There is no upper bound on the length. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {n a b c d i j m p q k : ℕ}

variable {g h : ℕ → ℤ}

theorem sparse_detect (u : Sparse n g) (v : Sparse n h)
    (e : ∀ i, i≤n → foldAt n g i=foldAt n h i)
    (p : 1≤(wing n (g-h)).card) (q : 1≤(wing n (g-rev n h)).card) :
    highScore n g ≠ highScore n h := by
  obtain ⟨s,t⟩ := fold_skew e
  have d := pair_disjoint u v e
  have b := pair_bound (J:=wing n (g-h) ∪ wing n (g-rev n h)) u.toSmall
    (fun _ r => (asymmetric_weight u v e r).1) (fun _ r => (asymmetric_weight u v e r).2)
  rw [card_union_of_disjoint d] at b
  rw [← sub_ne_zero,bil_diff s]
  by_cases w : (wing n (g-h)).card=1
  · apply wings_detect s t d w q (by omega)
    intro z i a
    obtain ⟨x,y⟩ := in_wing.mp a
    have l : i≤n := by omega
    have f := b.2 (by omega) i (mem_union_right _ a)
    have r := (e i l).symm.trans f
    unfold foldAt at r
    rw [add_comm] at r
    exact diff_unit (u.letters i l) (v.letters _ (Nat.sub_le n i)) (u.pos _ (Nat.sub_le n i))
      (v.pos i l) f r y
  rw [bil_comm]
  apply wings_detect t s d.symm (by omega) p (by omega)
  intro z i a
  obtain ⟨x,y⟩ := in_wing.mp a
  have l : i≤n := by omega
  have f := b.2 (by omega) i (mem_union_left _ a)
  have r := (e i l).symm.trans f
  exact diff_unit (u.letters i l) (v.letters i l) (u.pos _ (Nat.sub_le n i))
    (v.pos _ (Nat.sub_le n i)) f r y

theorem reconstruct (u : Sparse n g) (v : Sparse n h) (x : lowScore n g=lowScore n h)
    (y : highScore n g=highScore n h) :
    (∀ i, i≤n → g i=h i) ∨ (∀ i, i≤n → g i=h (n-i)) := by
  have e := (low_iff u.toSmall v.toSmall).mp x
  obtain ⟨r,s⟩ := fold_skew e
  by_cases a : wing n (g-h)=∅
  · exact Or.inl fun i m => sub_eq_zero.mp (wing_zero r a m)
  by_cases b : wing n (g-rev n h)=∅
  · exact Or.inr fun i m => sub_eq_zero.mp (wing_zero s b m)
  exact (sparse_detect u v e (card_pos.mpr (nonempty_iff_ne_empty.mpr a))
    (card_pos.mpr (nonempty_iff_ne_empty.mpr b)) y).elim

end Hex.Honey.Radial